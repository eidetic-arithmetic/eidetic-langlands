"""Finite checks for The flags forced by inertia. Python 3 and NumPy."""
from itertools import product
import numpy as np


def rank(a, p):
    a = a.copy() % p
    r = 0
    for i in range(a.shape[1]):
        pivot = next((j for j in range(r, len(a)) if a[j, i]), None)
        if pivot is None:
            continue
        a[[r, pivot]] = a[[pivot, r]]
        a[r] = a[r] * pow(int(a[r, i]), -1, p) % p
        for j in range(r+1, len(a)):
            a[j] = (a[j] - a[j, i]*a[r]) % p
        r += 1
    return r


def power(x, r, p):
    z = np.eye(len(x), dtype=int)
    for _ in range(r):
        z = z @ x % p
    return z


def zero(x, p):
    return not np.any(x % p)


def check(n, p, q):
    mats = [np.array(a).reshape(n, n) for a in product(range(p), repeat=n*n)]
    gl = [a for a in mats if rank(a, p) == n]
    eye = np.eye(n, dtype=int)
    nils = [x for x in mats if np.any(x) and zero(power(x, n, p), p)]
    checks = [0, 0, 0, 0]
    for s in gl:
        powers = [power(s, i, p) for i in range(q+1)]
        sq = powers[q]
        conjugators = [h for h in gl if zero(h@s-sq@h, p)]
        if not conjugators:
            continue
        for N in nils:
            if not zero(s@N - N@sq, p):
                continue
            # Preservation of ker N^i via stacked row spaces.
            columns = []
            k = 0
            for i in range(1, n+1):
                f = power(N, i, p)
                r = rank(f, p)
                assert rank(np.vstack([f, f@s]), p) == r
                columns.append(n-r-k)
                k = n-r
            # Ambient derivative of L at this S.
            def tangent(x):
                return x@N-N@sum(powers[i]@x@powers[q-1-i] for i in range(q))
            jac = np.stack([tangent(x).ravel() for x in np.eye(n*n, dtype=int).reshape(-1,n,n)])
            assert rank(jac, p) == n*n-sum(b*b for b in columns)
            checks[0] += 1
        for h in conjugators:
            checks[1] += 1
            for t in range(1, p):
                if pow(t, q, p) != t:
                    continue
                Q = sum(pow(t,q-1-i,p)*powers[i] for i in range(q))
                for z in range(1, p):
                    direct = np.hstack([h-z*Q, t*eye-sq])
                    coinv = np.hstack([h-q*z*eye, t*eye-s])
                    assert rank(direct, p) == rank(coinv, p)
                    # Check all column coefficients by actual block powering.
                    for w in np.eye(2*n, dtype=int):
                        S = np.block([[s, w[:n,None]], [np.zeros((1,n),int), np.array([[t]])]])
                        H = np.block([[h, w[n:,None]], [np.zeros((1,n),int), np.array([[z]])]])
                        assert zero((H@S-power(S,q,p)@H)[:n,-1]-direct@w, p)
                    checks[2] += 1
            if n == 2:
                for N in mats:
                    if not np.any(N) or not zero(s@N-N@sq, p):
                        continue
                    d = sum(powers[i]@h@N@powers[q-1-i] for i in range(q))
                    if not zero(N@h-d, p):
                        continue
                    assert zero(N@h-q*powers[q-1]@h@N,p)
                    assert zero(power(N,n,p),p) == zero(power(h@N,n,p),p)
                    checks[3] += 1
    assert all(checks[:3])
    if n == 2:
        assert checks[3]
    print(f'n={n} ell={p} q={q}: twisted, pairs, columns, critical = {checks}')


if __name__ == '__main__':
    for case in [(2, 2, 3), (2, 3, 2), (2, 3, 4), (3, 2, 3)]:
        check(*case)


def check_pencils():
    # All invertible centralizers for the (2,1) representative over F3.
    t = np.zeros((3, 3), dtype=int)
    t[0, 1] = 1
    identity = np.eye(3, dtype=int)
    good = 0
    for x, y in product((1, 2), repeat=2):
        for b, c, d in product(range(3), repeat=3):
            phi = np.array([[x, b, c], [0, x, 0], [0, d, y]])
            finite = all(rank(np.vstack([a, h-z*identity]), 3) >= 2
                         for a, h in [(t, phi), (t.T, phi.T)] for z in (1, 2))
            cyclic = any(rank(np.array([identity, a, a@a]).reshape(3, 9), 3) == 3
                         for a in (identity+t+s*phi for s in range(3)))
            assert cyclic == finite == (x != y or c*d != 0)
            good += int(finite)
    print('Finite common lines and quotients, cyclic pencil:', good, 'of 108')


def check_socle():
    # Multiply the actual ordered trace substitutions in the truncated ring.
    p = 5
    tested = 0
    for u in product(range(1, p), repeat=3):
        f = {(0, 0, 0): 1}
        for i in range(3):
            for _ in range(p-1):
                g = {}
                for alpha, val in f.items():
                    for j in range(3):
                        if alpha[j] == p-1:
                            continue
                        beta = tuple(a + int(j == r) for r, a in enumerate(alpha))
                        g[beta] = (g.get(beta, 0) + val*u[j]**i) % p
                f = g
        assert f.get((4, 4, 4), 0) == int(len(set(u)) == 3)
        tested += 1
    print('Ordered socle tests over F5:', tested)


if __name__ == '__main__':
    check_pencils()
    check_socle()
