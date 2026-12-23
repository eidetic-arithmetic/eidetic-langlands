"""Independent local calculations for The missing map and the missing object.
Run with Python 3 and SymPy. No downloaded data required.
"""
from itertools import product
import sympy as sp


def rank(columns, p):
    pivots = {}
    for col in columns:
        col = [int(x) % p for x in col]
        while any(col):
            i = next(i for i, x in enumerate(col) if x)
            if i not in pivots:
                pivots[i] = [(x * pow(col[i], -1, p)) % p for x in col]
                break
            col = [(x - col[i] * y) % p for x, y in zip(col, pivots[i])]
    return len(pivots)


def local_basis(equations, c, p):
    # Independently cap each parameter. Equality at two successive caps
    # makes (c_i^cap) equal to its maximal ideal multiple locally.
    previous = 0
    for cap in range(1, 40):
        gb = sp.groebner(equations + [x**cap for x in c], *c,
                         modulus=p, order='grevlex')
        leading = [poly.LM(order=gb.order).exponents for poly in gb.polys]
        basis = [a for a in product(range(cap), repeat=len(c))
                 if all(any(x < y for x, y in zip(a, b)) for b in leading)]
        if len(basis) == previous:
            return gb, basis
        previous = len(basis)
    raise AssertionError("increase cap")


def check(p, n, q, expected):
    c = sp.symbols(f'c1:{n+1}')
    T = sp.zeros(n)
    for i in range(n - 1):
        T[i+1, i] = 1
    T[:, n-1] = -sp.Matrix(c[::-1])
    fT = T + T**p if q is None else (sp.eye(n) + T)**q - sp.eye(n)
    equations = [a-b for a, b in zip(fT.charpoly().all_coeffs()[1:], c)]
    gb, basis = local_basis(equations, c, p)
    h = len(basis)
    # Multiply by the companion on C_n^n using the standard monomial basis.
    M = sp.zeros(n*h)
    for j, a in enumerate(basis):
        mon = sp.prod(x**e for x, e in zip(c, a))
        for i in range(n-1):
            M[(i+1)*h+j, i*h+j] = 1
        for i, x in enumerate(reversed(c)):
            rem = sp.Poly(gb.reduce(-x*mon)[1], *c, modulus=p).as_dict()
            for b, v in rem.items():
                M[i*h+basis.index(b), (n-1)*h+j] = v
    power = sp.eye(n*h)
    ranks = [n*h]
    while ranks[-1]:
        power = (M * power).applyfunc(lambda x: x % p)
        ranks.append(rank(power.tolist(), p))
        assert ranks[-1] < ranks[-2]
    ranks.append(0)
    blocks = {i: ranks[i-1]-2*ranks[i]+ranks[i+1]
              for i in range(1, len(ranks)-1)
              if ranks[i-1]+ranks[i+1] != 2*ranks[i]}
    print(f"p={p} n={n} q={q or 'additive'} length={h} blocks={blocks}")
    assert (h, blocks) == expected


if __name__ == '__main__':
    check(3, 2, 4, (6, {3: 2, 6: 1}))
    check(3, 3, 4, (12, {3: 3, 6: 2, 15: 1}))
    check(3, 3, None, (18, {3: 3, 6: 2, 33: 1}))
    check(2, 2, 7, (10, {2: 1, 18: 1}))


def linear_test(p, P, s, d):
    """Expand powers with independent symbolic substitution coefficients."""
    from math import factorial
    from functools import lru_cache
    # Build the exact nonzero terms of a generic linear form to power a.
    terms = []
    for a in range(P):
        terms.append([v for v in product(range(a+1), repeat=d)
                      if sum(v) == a and
                      (factorial(a) // sp.prod(factorial(i) for i in v)) % p])
    @lru_cache(None)
    def expand(alpha):
        states = {(0,) * d}
        for a in alpha:
            # Rows use disjoint parameters, so different choices do not cancel.
            states = {tuple(i+j for i, j in zip(u, v))
                      for u in states for v in terms[a]
                      if all(i+j < P for i, j in zip(u, v))}
        return bool(states)
    surviving = 0
    for alpha in product(range(P), repeat=s):
        j = 1
        fits = True
        while j < P:
            fits &= sum(a // j for a in alpha) <= d * (P // j - 1)
            j *= p
        assert fits == expand(tuple(sorted(alpha))), (alpha, p, P, d)
        surviving += fits
    print(f'linear p={p} P={P} s={s} d={d} survived={surviving}/{P**s}')


def nonlinear_test(p, P, variables, generators):
    """Check (*) by repeated products in a polynomial quotient."""
    G = sp.groebner([f**P for f in generators], *variables, modulus=p,
                    order='grevlex')
    level = {sp.Integer(1)}
    limit = len(variables) * (P-1) + 1
    for degree in range(1, limit+1):
        level = {G.reduce(sp.expand(r*f))[1] for r in level for f in generators}
        level.discard(0)
        if not level:
            break
    assert not level
    print(f'nonlinear d={len(variables)} p={p} P={P} first zero={degree} bound={limit}')
    return degree


if __name__ == '__main__':
    for case in [(2, 4, 4, 2), (2, 8, 4, 3), (3, 9, 4, 2), (3, 3, 6, 4)]:
        linear_test(*case)
    x, y, z = sp.symbols('x y z')
    nonlinear_test(2, 4, (x, y), [x**3+y**2, x*y, y**3])
    # Gorenstein algebra with Hilbert function (1,3,1).
    nonlinear_test(2, 4, (x, y, z), [x*y, y*z, x*z, x**2-y**2, y**2-z**2])
    assert nonlinear_test(2, 4, (x, y, z), [x, y, z]) == 10


def four_variable_test():
    """P=4. Multiply a nine-generator ideal in characteristic two.
    Modulo fourth powers we have x_i^4 x_j^4=0 for distinct i,j and
    x_i^8=x_0^8. Therefore x_0^12=0. Use normal monomials for these
    relations and row-reduce over F2 at each step.
    """
    def reduce_monomial(a):
        h = sum(e // 4 for e in a)
        if h >= 3 or (h == 2 and max(a) < 8):
            return None
        if h == 2:
            return (8+a[0] % 4,) + tuple(e % 4 for e in a[1:])
        return a

    def term(i, j):
        return tuple(int(i == t)+int(j == t) for t in range(4))

    generators = [(term(i, j),) for i in range(4) for j in range(i)]
    generators += [(term(i, i), term(0, 0)) for i in range(1, 4)]
    level = [{(0, 0, 0, 0)}]
    ranks = []
    for _ in range(13):
        pivots = {}
        for row in level:
            for g in generators:
                out = set()
                for x in row:
                    for y in g:
                        v = reduce_monomial(tuple(a+b for a, b in zip(x, y)))
                        if v is not None:
                            out.symmetric_difference_update({v})
                while out:
                    v = max(out)
                    if v not in pivots:
                        pivots[v] = out
                        break
                    out ^= pivots[v]
        level = list(pivots.values())
        ranks.append(len(level))
        if not level:
            break
    print('four-variable product ranks', ranks)
    assert not level


def disk_check(p, a, b, parity):
    """Compute the transgression on an actual signed tensor power of a disk.
    For a>1 use F4 or F8 and the polynomial basis as shift coefficients.
    """
    P = p**a
    assert a == 1 or (p == 2 and a in (2, 3))

    def add(x, y):
        return x ^ y if p == 2 else (x+y) % p

    def mul(x, y):
        if a == 1:
            return (x*y) % p
        ans = 0
        while y:
            if y & 1:
                ans ^= x
            y >>= 1
            x <<= 1
            if x & P:
                x ^= P | 3  # X^a + X + 1
        return ans

    def axpy(vec, scale, rhs):
        for i, c in rhs.items():
            vec[i] = add(vec.get(i, 0), mul(scale, c))
            if not vec[i]:
                del vec[i]
        return vec

    def sign(n):
        return p-1 if n % 2 else 1

    def horiz(vec):
        out = {}
        for mask, coeff in vec.items():
            for i in range(P):
                if mask >> i & 1:
                    k = (b-1)*i + (mask % (1 << i)).bit_count()
                    axpy(out, mul(sign(k), coeff), {mask ^ (1 << i): 1})
        return out

    def shift(mask):
        out = {}
        odds = [i for i in range(P) if ((mask >> i & 1)+b-1) % 2]
        for j in range(a):
            perm = [(i+1) % P if a == 1 else i ^ (1 << j) for i in range(P)]
            inv = sum(perm[i] > perm[t] for i in odds for t in odds if i < t)
            target = sum(1 << perm[i] for i in range(P) if mask >> i & 1)
            axpy(out, mul(p**j, sign(inv)), {target: 1})
            axpy(out, mul(p**j, sign(1)), {mask: 1})
        return out

    def vertical(mask, j):
        z = {mask: sign(P*(b-1)+mask.bit_count())}
        for _ in range(1 if j % 2 == 0 else p-1):
            out = {}
            for i, c in z.items():
                axpy(out, c, shift(i))
            z = out
        return z

    # Cancel successive horizontal boundaries by lifting vertically.
    v = {(1 << P)-1: 1}
    for step in range(1, P):
        j = parity + step
        target = axpy({}, sign(1), horiz(v))
        pivots = {}
        for mask in range(1 << P):
            if mask.bit_count() != P-step:
                continue
            x, y = vertical(mask, j), {mask: 1}
            while x:
                i = min(x)
                if i not in pivots:
                    inv = next(t for t in range(1, P) if mul(x[i], t) == 1)
                    pivots[i] = axpy({}, inv, x), axpy({}, inv, y)
                    break
                scale = mul(sign(1), x[i])
                axpy(x, scale, pivots[i][0])
                axpy(y, scale, pivots[i][1])
        v = {}
        while target:
            i = min(target)
            x, y = pivots[i]
            axpy(v, target[i], y)
            axpy(target, mul(sign(1), target[i]), x)
    result = horiz(v)
    assert set(result) == {0}
    return result[0]


if __name__ == '__main__':
    for p, a in [(2, 1), (3, 1), (2, 2), (5, 1), (2, 3)]:
        units = [disk_check(p, a, b, j) for b in (1, 2) for j in (0, 1)]
        print(f'disk P={p**a} transgression units={units}')
    linear_test(2, 4, 7, 4)
    four_variable_test()
