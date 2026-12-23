"""Finite checks for Part XIV. No representation-theoretic input is certified."""
from itertools import product, permutations, combinations
from math import factorial
from fractions import Fraction as Q


def lattice_checks():
    # Column (a,b) means t^a R + t^b R in the two coordinate lines.
    def scale(v, j):
        return tuple(x+j for x in v)

    def ideal(u, v):  # scalar multipliers taking u into v
        return max(y-x for x, y in zip(u, v))

    count = 0
    for a in range(2, 51):
        for j in range(1, a):
            x, y = (0, a), (j, j)
            assert tuple(map(min, x, y)) == (0, j)
            assert tuple(map(max, x, y)) == scale((0, a-j), j)
            # Multiplication by the radical on L_j has codimension two.
            assert (min(1, j), min(a, 1+j)) == (1, 1+j)
            count += 1
    normalizers = []
    for a, b, i, j in product(range(-9, 10), range(-9, 10), range(2), range(2)):
        u, v = (a, a+i), (b, b+j)
        if (ideal(u, v), ideal(v, u)) == (0, 1):
            normalizers.append((i, j, b-a))
    assert set(normalizers) == {(1, 0, 0), (0, 1, -1)}
    print(count, "periodic steps and", len(normalizers), "normalizing lattices")


def incidence():
    # Factor x_j - Q*x_k vanishes exactly when j is the source, k its target.
    checks = 0
    for n in range(2, 8):
        for order in permutations(range(n)):
            values = [2**(n-i) for i in order]
            zeros = {(order[j], order[k]) for j, k in combinations(range(n), 2)
                     if values[j] == 2*values[k]}
            for i in range(n-1):
                flag = all(not (i in order[:j] and i+1 not in order[:j])
                           for j in range(n+1))
                assert flag == ((i, i+1) not in zeros)
                for l, r in combinations(range(n+1), 2):
                    blocks = (order[:l], order[l:r], order[r:])
                    def decide(groups):
                        for g in groups:
                            if i in g or i+1 in g:
                                return i+1 in g and (i not in g or g.index(i+1) < g.index(i))
                    assert flag == decide(blocks) == decide((order[:r], order[r:]))
                    checks += 1
    print(checks, "ordered flag and allocation tests")


def coherence():
    # Units on ordered pairs of differently labelled points. Evaluate in Q.
    pts = [(0, Q(2)), (0, Q(3)), (1, Q(5)), (1, Q(7)), (2, Q(11))]
    def p(a, b):
        i, x = a
        j, y = b
        return Q(1+i+2*j)*x**(j-1)*y**(i+2)
    def v(xs):
        ans = Q(1+len(xs))
        for i, x in xs:
            ans *= x**(len(xs)-i)
        return ans
    def u(xs, ys, gauge=False):
        ans = v(xs)*v(ys)/v(xs+ys) if gauge else Q(1)
        for x in xs:
            for y in ys:
                ans *= p(x, y)
        return ans
    count = 0
    for a, b in permutations(pts, 2):
        for gauge in [True, False]:
            assert u([a], [b], gauge)/u([b], [a], gauge) == p(a, b)/p(b, a)
    for word in permutations(pts):
        f = g = Q(1)
        for i in range(len(word)):
            f *= u(word[:i], word[i:i+1], True)
            g *= u(word[:i], word[i:i+1])
        assert f/g == Q(1, v(word))*prod(v([a]) for a in word)
        for a, b in combinations(range(6), 2):
            x, y, z = word[:a], word[a:b], word[b:]
            assert u(x, y, True)*u(x+y, z, True) == u(y, z, True)*u(x, y+z, True)
            count += 1
    print(count, "associativity tests with nontrivial changes of identification")


def prod(xs):
    ans = 1
    for x in xs:
        ans *= x
    return ans


def precision():
    # Sylvester determinant via permutations, along a transverse direction.
    def resultant_order(a, b):
        if a > b:
            a, b = b, a
        n = a+b
        rows = [{j: 0} for j in range(b)] + [{j: 0, j+b: 1} for j in range(a)]
        det = [0]*(n+1)
        for cols in product(*rows):
            if len(set(cols)) != n:
                continue
            sign = (-1)**sum(x > y for x, y in combinations(cols, 2))
            det[sum(r[k] for r, k in zip(rows, cols))] += sign
        return next(i for i, x in enumerate(det) if x)
    table = {(a, b): resultant_order(a, b) for a, b in product(range(1, 9), repeat=2)}
    count = 0
    for sizes in product(range(1, 7), repeat=4):
        loss = sum(table[a, b] for a, b in zip(sizes, sizes[1:]))
        assert loss == sum(min(a, b) for a, b in zip(sizes, sizes[1:]))
        count += 1
    # All sheets at a distinct chain. For a matrix unit its vanishing factors
    # are exactly the links carried from a stable to an unstable order.
    for n in range(2, 7):
        masks = [sum(1 << i for i in range(n-1) if w.index(i+1) < w.index(i))
                 for w in permutations(range(n))]
        assert len(masks) == factorial(n)
        assert max((a & ~b).bit_count() for a in masks for b in masks) == n-1
    print(count, "cluster profiles and 5 distinct-chain maxima")


def tests_on_maps():
    # Direct 2x2 determinant tests in F_5 on rank one perturbations.
    p = 5
    count = 0
    for a, b, c, d in product(range(p), repeat=4):
        roots = [z for z in range(1, p)
                 if ((1-z*a*c)*(1-z*b*d)-z*z*a*b*c*d) % p == 0]
        assert len(roots) <= 1
        assert (pow(roots[0], -1, p) if roots else 0) == (a*c+b*d) % p
        count += 1
    print(count, "rank-one failure tables")


def conjugation():
    # Determinant of conjugation in the full four-dimensional matrix space.
    p, tested = 5, 0
    perms = [(perm, (-1)**sum(i > j for i, j in combinations(perm, 2)))
             for perm in permutations(range(4))]
    for a, b, c, d in product(range(p), repeat=4):
        det = (a*d-b*c) % p
        if not det:
            continue
        g, h = ((a, b), (c, d)), ((d, -b), (-c, a))
        m = [[g[i][k]*h[l][j]*pow(det, -1, p) % p
              for k, l in product(range(2), repeat=2)]
             for i, j in product(range(2), repeat=2)]
        assert sum(sign*prod(m[i][j] for i, j in enumerate(perm))
                   for perm, sign in perms) % p == 1
        tested += 1
    assert tested == (p*p-1)*(p*p-p)
    print(tested, "conjugation determinants")


if __name__ == "__main__":
    lattice_checks()
    incidence()
    coherence()
    precision()
    tests_on_maps()
    conjugation()
