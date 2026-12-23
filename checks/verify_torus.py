"""Finite tests for The Map Lost on the Torus. Run with Python 3, assertions on.
Sparse pairs (i,j) denote t^i (d-1)^j in a truncated polynomial ring.
No geometric functor or universal statement is tested here.
"""
from math import comb

def check(q, ell, x):
    m = 1
    while (q-1) % (ell*m) == 0:
        m *= ell
    e, r = (q-1)//m, (m-1)//2
    assert m > 1 and ell % 2 and x % ell
    def add(*args):
        d = {}
        for a in args:
            for k,v in a.items():
                d[k] = (d.get(k,0)+v) % ell
        return {k:v for k,v in d.items() if v}
    def mul(a,b):
        return add(*({(i+k,j+l):v*w} for (i,j),v in a.items()
                     for (k,l),w in b.items() if i+k<=r and j+l<m))
    def const(n):
        return add({(0,0):n})
    def scale(n,a):
        return mul(const(n),a)
    def sub(a,b):
        return add(a,scale(-1,b))
    def matrix(a,b,d,f):
        return ((a,b),(d,f))
    def diag(a):
        return matrix(a,{},{},a)
    def op(f,A,B):
        return tuple(tuple(f(a,b) for a,b in zip(row,col)) for row,col in zip(A,B))
    def mm(A,B):
        return tuple(tuple(add(*(mul(A[i][h],B[h][j]) for h in range(2)))
                     for j in range(2)) for i in range(2))
    def power(A,n):
        out = diag(const(1))
        while n:
            if n%2:
                out = mm(out,A)
            A = mm(A,A)
            n //= 2
        return out
    t,one = {(1,0):1},const(1)
    d = add(one,{(0,1):1})
    c = one
    for i in range(1,r+1):
        residual = sub(add(one,t),mul(c,c))
        c = add(c,scale(pow(2,-1,ell),residual))
    assert mul(c,c) == add(one,t)
    Y = matrix({},one,t,{})
    S = mm(diag(d),op(add,diag(c),Y))
    b = {(r,0):e*x*pow(2,-1,ell)%ell}
    F = matrix(add(const(x),b),{},{},sub(const(x),b))
    assert mm(F,S) == mm(power(S,q),F)
    M = op(sub,S,diag(one))
    N = matrix({},{(r,0):1},{},{})
    assert power(M,m) == power(Y,m) == N
    assert op(sub,mm(F,Y),mm(Y,F)) == mm(diag(const(e*x)),N)
    assert power(M,2*m-1) == matrix({},{(r,m-1):1},{},{})
    assert power(M,2*m) == diag({})
    fixed = op(sub,op(add,diag(c),Y),diag(one))
    assert power(fixed,m) == N and power(fixed,m+1) == diag({})
    torus = diag(sub(d,one))
    assert power(torus,m-1) != diag({}) and power(torus,m) == diag({})
    # Coefficients of the tame equation before taking its trace quotient.
    assert all(comb(q,i)%ell==0 for i in range(2,m))
    assert (comb(q,m)-e)%ell==0

def gluing(q, ell):
    """Use the group basis, independent of the truncated-ring matrix test."""
    m = 1
    while (q-1) % (ell*m) == 0:
        m *= ell
    # g is cyclic permutation.  D=g-1 is the differential of (4).
    def D(v):
        return tuple((v[i-1]-v[i]) % ell for i in range(m))
    unit = (1,) + (0,)*(m-1)
    zero, norm = (0,)*m, (1,)*m
    assert D(norm) == zero and sum(norm) % ell == 0
    # The degree-one generator is a unit modulo im(D).  Vary its
    # representative by a boundary, and the homotopy by every cycle.
    count = 0
    for s in range(1, ell):
        alpha = tuple((s*u + w) % ell for u,w in zip(unit, D(unit)))
        for c in range(ell):
            h = tuple((a+c) % ell for a in alpha)
            power = D(unit)
            for _ in range(1, m):
                assert D(h) == tuple((s*v+w) % ell for v,w in zip(power,D(power)))
                h, power = D(h), D(power)
            assert power == zero and h == (s,)*m and D(h) == zero
            # Tensor with the independent regular determinant factor.
            last = unit
            for _ in range(m-1):
                last = D(last)
            assert last == norm and D(last) == zero and last[0]*h[0] % ell
            count += 1
    return count

# Checks for the frame calculation, with no geometric comparison assumed.
def check_resolution():
    from random import Random
    rand = Random(1649)
    def mat(rows):
        return [list(row) for row in rows]
    def eye(s):
        return [[s,0],[0,s]]
    def plus(*args):
        return [[sum(entries) for entries in zip(*rows)] for rows in zip(*args)]
    def scale(a,M):
        return [[a*t for t in row] for row in M]
    def dot(A,B):
        return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)]
                for row in A]
    def blocks(*rows):
        return [sum(map(list,row),[]) for group in rows for row in zip(*group)]
    def tr(M):
        return sum(row[i] for i,row in enumerate(M))
    def traceless():
        a,b,c=(rand.randrange(-6,7) for _ in range(3))
        return mat(((a,b),(c,-a)))
    zero = eye(0)
    for _ in range(512):
        X,Y,Z=traceless(),traceless(),traceless()
        d=rand.randrange(-7,8)
        A=blocks([plus(X,eye(d)),Y])
        B=blocks([Y],[plus(scale(-1,X),eye(d))])
        C=plus(dot(X,Y),scale(-1,dot(Y,X)),scale(-2*d,Y))
        D=plus(dot(B,A),blocks([C,zero],[zero,C]))
        nZ=scale(-1,Z)
        odd=blocks([A,zero],[blocks([nZ,zero],[zero,nZ]),B])
        even=blocks([dot(blocks([Z,zero],[zero,Z]),B),D],
                    [dot(Z,Z),dot(A,blocks([Z,zero],[zero,Z]))])
        val=-tr(dot(Z,C))
        assert val%2==0
        for product in dot(odd,even),dot(even,odd):
            assert product==[[val//2 if i==j else 0 for j in range(6)]
                             for i in range(6)]
    print("512 two-sided identities (15) checked over the integers")

def check_sizes():
    def dim(n):
        return comb(n+2,2) if n>=0 else 0
    for m in (3,5,7,9,11,25,27):
        R,F,P=([0]*161 for _ in range(3))
        for i in range(161):
            for a in range(i//(m-1)+1):
                b=i-(m-1)*a
                n=a+b
                R[i]+=dim(n)-(dim(n-m-1) if b>=m else 0)
                F[i]+=dim(n-1)-(dim(n-m) if b>=m else 0)
                P[i]+=2*n+2
        def at(V,i):
            return V[i] if i>=0 else 0
        for i in range(161):
            assert (at(R,i-1)+at(R,i-m+1)-F[i]-at(F,i-m)
                    ==2*at(P,i-m))
    print("1127 weighted Hilbert coefficients (12)-(13) checked")

if __name__ == "__main__":
    cases = [(4,3),(7,3),(19,3),(109,3),(11,5),(101,5),(29,7),(23,11)]
    for q,ell in cases:
        for x in range(1,ell):
            check(q,ell,x)
    print(sum(ell-1 for _,ell in cases), "nonreduced matrix witnesses checked")
    print(sum(gluing(q,ell) for q,ell in cases), "cyclic homotopy powers checked")
    check_resolution()
    check_sizes()
