"""Finite cross-checks for §§49, 53 and 56. Standard library, assertions required."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial
from random import Random


def transform(n, modulus):
    """Reduce the Fourier tree over Z/2^m. Check the inverse on all deltas
    simultaneously by the convolution kernel at the identity."""
    field = 5
    root = {2: 4, 4: 2}[modulus]
    identity = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))

    def mult(a, b):
        return tuple(tuple(sum(a[i][h]*b[h][j] for h in range(n)) % modulus
                           for j in range(n)) for i in range(n))

    def inverse(a):
        rows = [list(a[i]+identity[i]) for i in range(n)]
        for j in range(n):
            i = next(i for i in range(j, n) if rows[i][j] % 2)
            rows[i], rows[j] = rows[j], rows[i]
            u = pow(rows[j][j], -1, modulus)
            rows[j] = [(x*u) % modulus for x in rows[j]]
            for i in range(n):
                if i != j:
                    u = rows[i][j]
                    rows[i] = [(x-u*y) % modulus for x, y in zip(rows[i], rows[j])]
        return tuple(tuple(row[n:]) for row in rows)

    def step(j, k, frequencies):
        if j == 1:
            yield k, frequencies
            return
        for row in product(range(modulus), repeat=j-1):
            # A primitive row, completed to an invertible matrix, with
            # nonzero lift of the trivial class.
            val = min([x & -x for x in row if x] or [modulus])
            prim = [x//val for x in row] if any(row) else list(identity[j-2][:j-1])
            pivot = next(i for i, x in enumerate(prim) if x % 2)
            mat = tuple(identity[i] for i in range(j-1) if i != pivot)
            mat += (tuple(prim+[0]*(n-j+1)),)+identity[j-1:]
            yield from step(j-1, mult(k, inverse(mat)), (val,)+frequencies)

    upper = [(i, j) for i in range(n) for j in range(i+1, n)]
    kernel = Counter()
    leaves = list(step(n, identity, ()))
    assert len(leaves) == modulus**len(upper)
    for k, frequencies in leaves:
        ki = inverse(k)
        for values in product(range(modulus), repeat=len(upper)):
            u = [list(r) for r in identity]
            for (i, j), x in zip(upper, values):
                u[i][j] = x
            phase = sum(x*u[i][i+1] for i, x in enumerate(frequencies))
            kernel[mult(mult(k, u), ki)] += pow(root, phase, field)
    result = {x:y*pow(len(leaves), -1, field) % field for x, y in kernel.items()}
    assert {x:y for x, y in result.items() if y} == {identity:1}
    return len(leaves)


def forest(roots, q, p):
    # Direct graph traversal at each multiplicity, no resultant calculations.
    count = Counter(roots)
    loss = 0
    for height in range(1, 1+max(count.values())):
        todo = {x for x in count if count[x] >= height}
        while todo:
            stack = [todo.pop()]
            while stack:
                x = stack.pop()
                for y in (x*q % p, x*pow(q, -1, p) % p):
                    if y in todo:
                        todo.remove(y)
                        stack.append(y)
                        loss += 1
    return loss


def jets(roots, q, p, seed):
    """Compute elementary divisors directly on a coefficient line.
    No splitting of the roots in the matrix calculation."""
    n = len(roots)
    basis = list(product(*(range(n-i) for i in range(n))))
    d = len(basis)
    assert d == factorial(n)
    indices = {a:i for i, a in enumerate(basis)}
    limit = n+1
    rng = Random(seed)
    zero = (0,)*n

    # Monic input polynomial in descending order, with linear perturbation.
    poly = [1]
    for r in roots:
        poly = [((poly[i] if i < len(poly) else 0) - (r*poly[i-1] if i else 0)) % p
                for i in range(len(poly)+1)]
    tangent = [0]+[rng.randrange(p) for _ in range(n)]
    # Dividing successively by (X-x_i) gives the triangular basis relations.
    rel = []
    for i in range(n):
        out = []
        for j in range(1, n-i+1):
            for powers in product(range(j+1), repeat=i):
                h = j-sum(powers)
                if h < 0:
                    continue
                exp = powers+(-j,)+(0,)*(n-i-1)
                for t, coeff in enumerate((poly[h], tangent[h])):
                    if coeff:
                        out.append((exp, t, -coeff))
        rel.append(out)

    @lru_cache(None)
    def reduce(exp):
        if exp in indices:
            return ((indices[exp], 0, 1),)
        i = max(i for i, x in enumerate(exp) if x >= n-i)
        ans = Counter()
        for delta, power, coeff in rel[i]:
            for r, t, c in reduce(tuple(x+y for x, y in zip(exp, delta))):
                if t+power < limit:
                    ans[r, t+power] += c*coeff
        return tuple((r, t, x % p) for (r, t), x in ans.items() if x % p)

    def simple(f, i):
        ans = Counter()
        for a, coeff in f.items():
            ans[a] -= coeff
            x, y = a[i:i+2]
            for h in range(abs(x-y)):
                u, v = max(x,y)-1-h, min(x,y)+h
                c = coeff if x > y else -coeff
                ans[a[:i]+(u+1, v)+a[i+2:]] += q*c
                ans[a[:i]+(u, v+1)+a[i+2:]] -= c
        return {a:c % p for a, c in ans.items() if c % p}

    # Enumerate reduced products T_w by breadth first search.
    words = {tuple(range(n)):[{a:1} for a in basis]}
    queue = list(words)
    for w in queue:
        for i in range(n-1):
            v = w[:i]+(w[i+1], w[i])+w[i+2:]
            if v not in words:
                words[v] = [simple(f, i) for f in words[w]]
                queue.append(v)
    assert len(words) == d

    # Columns for x^b T_w, storing coefficient of t^j in a sparse dictionary.
    # Echelon with unit leading pivots. Delay columns with zero constant
    # part to the next round, dividing by t. Previously chosen pivots remain.
    columns = []
    for imgs in words.values():
        for b in basis:
            col = [Counter() for _ in range(limit)]
            for j, f in enumerate(imgs):
                for a, coeff in f.items():
                    for r, t, c in reduce(tuple(x+y for x,y in zip(a,b))):
                        col[t][j*d+r] += c*coeff
            columns.append([{r:c % p for r,c in level.items() if c % p}
                            for level in col])
    pivots = {}
    orders = Counter()
    for step in range(limit):
        new = []
        for col in columns:
            while col[0]:
                row = min(col[0])
                x = col[0][row]
                if row not in pivots:
                    inv = pow(x, -1, p)
                    pivots[row] = [{r:v*inv % p for r,v in level.items()} for level in col]
                    orders[step] += 1
                    break
                for level, pivot in zip(col, pivots[row]):
                    for r,v in pivot.items():
                        a = (level.get(r,0)-x*v) % p
                        if a:
                            level[r] = a
                        else:
                            level.pop(r, None)
            else:
                new.append(col[1:])
        columns = new
        if not columns:
            assert sum(orders.values()) == d*d
            return orders
    return None


def run():
    print("Leaf counts", [transform(n, m) for n,m in [(2,2),(2,4),(3,2),(3,4),(4,2)]])
    trials = [(7,2,(1,2)), (3,2,(1,2)), (7,2,(1,1,1)), (7,2,(1,2,4)),
              (7,2,(1,1,2)), (5,2,(1,2,4)), (5,2,(1,1,2,2)),
              (3,2,(1,1,2,2)), (7,2,(1,1,2,4)), (5,2,(1,2,3,4))]
    # Fixed reproducible directions, chosen off the resultant tangent cone.
    for (p,q,roots),seed in zip(trials,[1,5,1,6,1,1,1,3,1,3],strict=True):
        predicted = forest(roots,q,p)
        result = jets(roots,q,p,seed)
        assert result and max(result) == predicted
        if len(set(roots)) == len(roots):
            # Independently compare every elementary divisor with orderings.
            orders = list(permutations(roots))
            def counts(u,v):
                return sum(u.index(a)<u.index(b) and v.index(a)>v.index(b)
                           for a in roots for b in roots if (q*a-b)%p == 0 and a != b)
            assert Counter(counts(u,v) for u in orders for v in orders) == result
        # Total exponent against the determinant calculation on this line.
        cnt = Counter(roots)
        edge_weight = sum(min(cnt[a], cnt[a*q%p]) for a in cnt)
        if q%p == p-1:
            edge_weight //= 2
        assert sum(k*v for k,v in result.items())*4 == (
            factorial(len(roots))**2 * edge_weight * (2 if q%p == p-1 else 1))
        if len(roots)==2:
            assert result[1] == (2 if q%p == p-1 else 1)
        print('p_coeff',p,'q',q,'roots',roots,'seed',seed,'orders',dict(result),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    run()
