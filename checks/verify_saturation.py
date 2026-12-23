"""Finite checks for Part XV. These do not prove the categorical arguments."""
from itertools import product, permutations, combinations
from math import prod, factorial


def one_cycle():
    # Independently evaluate the integral alternating sum mod m*l and its
    # first-order formula mod l. Include nontrivial higher l-adic valuations.
    tests = 0
    for q, ell, e in [(2, 3, 2), (8, 3, 2), (4, 5, 2), (2, 7, 3),
                      (79, 7, 3), (2, 5, 4), (3, 11, 5), (3, 7, 6)]:
        assert pow(q, e, ell) == 1 and all(pow(q, i, ell) != 1 for i in range(1, e))
        m = 1
        while (q**e-1) % (m*ell) == 0:
            m *= ell
        mod = m*ell
        zeta = pow(q, m, mod)
        assert pow(zeta, e, mod) == 1 and (q-zeta) % m == 0
        b = prod(sum(q**k for k in range(i)) for i in range(1, e+1))
        eps = b//m % ell
        db = sum(k*pow(q, k-1, ell) for k in range(1, e))
        db *= prod(sum(q**k for k in range(i)) for i in range(1, e))
        assert b % m == 0 and eps and db % ell
        pairs = list(combinations(range(e), 2))
        for lam in range(1, min(ell, 5)):
            xs = tuple(lam*pow(zeta, i, mod) % mod for i in range(e))
            vand = prod(xs[i]-xs[j] for i, j in pairs)
            coeff = []
            for perm in permutations(range(e)):
                y = [xs[i] for i in perm]
                sign = (-1)**sum(perm[i] > perm[j] for i, j in pairs)
                factors = [q*y[i]-y[j] for i, j in pairs]
                val = prod(factors)
                assert val % m == 0
                deriv = sum(y[i]*prod(factors[:k]+factors[k+1:])
                            for k, (i, _) in enumerate(pairs))
                coeff.append((y, val*sign % mod, deriv*sign % ell))
            powers = list(product(range(3), repeat=e))[:80]
            powers += [tuple((i == j)*(-1) for j in range(e)) for i in range(e)]
            for exps in powers:
                integral = tangent = 0
                for y, val, deriv in coeff:
                    f = prod(pow(t, a, mod) for t, a in zip(y, exps))
                    integral += val*f
                    tangent += deriv*f
                integral = integral*pow(vand, -1, mod) % mod
                assert integral % m == 0
                assert integral//m == eps*tangent*pow(vand*db, -1, ell) % ell
                if not any(exps):
                    assert integral == b % mod
                tests += 1
    print(tests, "cycle transfer values including inverse monomials")


def quiver():
    # All paths with vector spaces of dimension two over F2 through length 3.
    # Vectors are two-bit numbers, and a matrix is its two column vectors.
    def apply(mat, v):
        return (mat[0] if v & 1 else 0) ^ (mat[1] if v & 2 else 0)

    def kernels(mats):
        n = len(mats)+1
        out = []
        for j in range(n):
            vecs = list(range(4))
            row = []
            for r in range(n+1):
                row.append(frozenset(i for i in range(4) if vecs[i] == 0))
                vecs = ([apply(mats[j+r], v) for v in vecs]
                        if j+r < n-1 else [0]*4)
            out.append(row)
        return out

    maps = list(product(range(4), repeat=2))
    checked = orbits = 0
    for n in (2, 3, 4):
        words = {}
        for mats in product(maps, repeat=n-1):
            K = kernels(mats)
            dims = [[len(a).bit_length()-1 for a in row] for row in K]
            word = tuple(j for r in range(1, n+1) for j in range(n)
                         for _ in range(dims[j][r]-dims[j][r-1]))
            profile = tuple(map(tuple, dims))
            assert words.setdefault(word, profile) == profile
            # Enumerate every full refinement at the vertices independently.
            good = 0
            for lines in product(range(1, 4), repeat=n):
                basis = [[0, lines[j], 1 if lines[j] != 1 else 2] for j in range(n)]
                used = [0]*n
                for j in word:
                    used[j] += 1
                    if j+1 == n:
                        continue
                    v = apply(mats[j], basis[j][used[j]])
                    if v and (used[j+1] == 0 or (used[j+1] == 1 and v != lines[j+1])):
                        break
                else:
                    good += 1
                    for j, row in enumerate(K):
                        assert all(len(a) != 2 or lines[j] in a for a in row)
                checked += 1
            assert good == 3**sum(1 not in row for row in dims)
        orbits += len(words)
    print(checked, "flag tests on", orbits, "path profiles")


def allocation():
    # Level of ordered generic points: dimension of maps from one allocation
    # to another equals the sum over refinement matrices of their allocations.
    tests = 0
    for n in range(1, 7):
        for a, b in product(range(1, 4), repeat=2):
            lhs = {}
            for s in [a, b]:
                counts = {}
                for f in product(range(s), repeat=n):
                    key = tuple(f.count(i) for i in range(s))
                    counts[key] = counts.get(key, 0)+1
                lhs[s] = counts
            rhs = {}
            def visit(rem, cells):
                if len(cells) == a*b-1:
                    z = cells+[rem]
                    key = (tuple(sum(z[i*b:i*b+b]) for i in range(a)),
                           tuple(sum(z[j::b]) for j in range(b)))
                    rhs[key] = rhs.get(key, 0)+factorial(n)//prod(map(factorial, z))
                    return
                for x in range(rem+1):
                    visit(rem-x, cells+[x])
            visit(n, [])
            for (r, c), val in rhs.items():
                assert val == lhs[a][r]*lhs[b][c]
                tests += 1
    print(tests, "refinement multiplicities")


def periodic():
    # Truncate the node, keeping an extra degree to avoid a spurious kernel.
    for order in range(1, 15):
        mon = {(a, b) for a, b in product(range(order+1), repeat=2)
               if a*b == 0 and a+b < order}
        for d in (0, 1):
            def mul(v, axis):
                x, y = v
                x, y = x+1-axis, y+axis
                return None if x*y else (x, y)
            kernel = {v for v in mon if mul(v, d) is None}
            image = {mul(v, 1-d) for v in mon if sum(v) < order-1} - {None}
            assert kernel == image
    print("28 truncated node annihilator tests")


if __name__ == "__main__":
    allocation()
    one_cycle()
    quiver()
    periodic()
