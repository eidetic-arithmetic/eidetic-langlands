"""Finite checks for Part VII of Eidetic Langlands. Standard library only.
Run with assertions enabled. These calculations cannot test equivalences of
categories, arbitrary coefficient fields or the full inverse limit.
"""
from itertools import product
from math import gcd, comb
from random import Random

def valuation(n,p):
    assert n
    j=0
    while n%p==0:
        j+=1
        n//=p
    return j

def residue(q,p):
    e=next(i for i in range(1,p) if pow(q,i,p)==1)
    return e,valuation(q**e-1,p)

def check_precision():
    count=0
    for p in (3,5,7):
        qs=[q for q in range(2,36) if q%p]+[127]
        for b in range(1,5):
            M=p**b
            for q in qs:
                e,v=residue(q,p)
                # Enumerate the actual exponents of the cyclic action.
                period=next(i for i in range(1,M+1) if pow(q,i,M)==1)
                for c in range(5):
                    # CRT with the jets and the prime-to-p characters.
                    permitted={pow(q,u,M) for u in range(1,period+1)
                        if gcd(u,period)==1 and (u-1)%e==0 and
                        (u-1)%gcd(period,p**c)==0}
                    for q2 in qs:
                        e2,v2=residue(q2,p)
                        expected=(q%p==q2%p and min(b,v)==min(b,v2) and
                                  (q-q2)%p**min(b,v+c)==0)
                        assert (q2%M in permitted)==expected
                        count+=1
    assert residue(2,5)==residue(127,5)==(4,1)
    assert valuation(127-2,5)==3
    return count

def cyclic(p,d):
    # Coefficients in powers of t, not powers of the augmentation variable.
    one=(1,)+(0,)*(d-1)
    def mul(f,g):
        out=[0]*d
        for i,x in enumerate(f):
            if x:
                for j,y in enumerate(g):
                    out[(i+j)%d]+=x*y
        return tuple(x%p for x in out)
    def power(f,r):
        out=one
        while r:
            if r%2:out=mul(f,out)
            r//=2
            if r:f=mul(f,f)
        return out
    def sigma(f,a):
        out=[0]*d
        for i,x in enumerate(f):out[i*a%d]+=x
        return tuple(x%p for x in out)
    def test(V,exhaustive):
        deriv=tuple(i*x%p for i,x in enumerate(V))
        F=mul(deriv,power(V,d-1))
        assert sigma(F,p)==tuple(x if i%p==0 else 0 for i,x in enumerate(F))
        if exhaustive and sum(deriv)%p:
            powers={power(V,a):a for a in range(1,d,p)}
            for a in range(1,d,p):
                assert powers.get(sigma(V,a),a)==a
        for a in range(1+p,d,p):
            if sigma(F,a)!=F: continue
            c=sum(F)%p
            assert F[0]==c and all(F[i]==0 for i in range(p,d,p))
            U=tuple(1 if i==0 else (x*pow(i,-1,p)%p if i%p else 0)
                    for i,x in enumerate(F))
            assert sigma(U,a)==U and sigma(U,p)==one
            removed=mul(V,power(U,p-1))
            assert all(x==0 or (i-c)%p==0 for i,x in enumerate(removed))
    return test

def check_log():
    # Every augmentation-one unit of F3[C9], including every coordinate.
    test=cyclic(3,9)
    for w in product(range(3),repeat=8):
        test(((1-sum(w))%3,)+w,True)
    rng=Random(15)
    for p,d in [(3,27),(5,25),(7,49)]:
        test=cyclic(p,d)
        for _ in range(80):
            w=tuple(rng.randrange(p) for i in range(d-1))
            test(((1-sum(w))%p,)+w,False)
    return 3**8,240

def check_blocks(p,q,N):
    # Work in the original coordinate x=S-1. Compute the rank of the
    # commutator map on radical monomials, then on its square. A drop
    # of less than the number of linear monomials detects a central lift.
    e,v=residue(q,p)
    mod=p**N.bit_length()
    while mod<N: mod*=p
    zeta=pow(q,mod,mod)
    a=q*pow(zeta,-1,mod)%mod
    def insert(row,basis):
        row={j:x%p for j,x in row.items() if x%p}
        while row:
            j=min(row)
            if j not in basis:
                basis[j]={w:x*pow(row[j],-1,p)%p for w,x in row.items()}
                return 1
            c=row[j]
            for w,x in basis[j].items():
                row[w]=(row.get(w,0)-c*x)%p
                if not row[w]:del row[w]
        return 0
    def poly_mul(u,v):
        return [sum(u[i]*v[h-i] for i in range(h+1))%p for h in range(N)]
    def subst(i,r):
        f=[1]+[0]*(N-1)
        h=[0]+[comb(r,j)%p for j in range(1,N)]
        for _ in range(i):f=poly_mul(f,h)
        return f
    def comm(i,j,t):
        row={}
        def add(w,b,c,v):
            if b+c>=N or not v:return
            key=w,b,c
            row[key]=row.get(key,0)+v
        # d*v and U*v and x*v. The d-power tag is recorded per generator.
        def push(w,b,c,u,v):
            add((w,u%e),b,c,v)
        for b,x in enumerate(subst(i,zeta)):push(0,b,j,t+1,x)
        push(0,i,j,t+1,-1)
        for b,x in enumerate(subst(i,a)):
            for c in (j,j+1):push(1,b,c,t,x)
        for c in (j,j+1):push(1,i,c,t,-1)
        push(2,i+1,j,t,1)
        # v*x via (U-1)^j d^t x and U^h x = [a^h](x) U^h.
        for h in range(j+1):
            r=pow(a,h,mod)*pow(zeta,t,mod)%mod
            for b,x in enumerate(subst(1,r)):
                for c in range(h+1):
                    push(2,i+b,c,t,-x*comb(j,h)*(-1)**(j-h)*comb(h,c))
        return row
    basis={}
    for deg in range(N-1,1,-1):
        for i,t in product(range(deg+1),range(e)):
            insert(comm(i,deg-i,t),basis)
    linear=sum(1-insert(comm(i,1-i,t),basis) for i,t in product(range(2),range(e)))
    assert (linear>0)==(N<=p**v),(p,q,N,linear)
    return linear

if __name__=='__main__':
    assert __debug__
    print('Finite orientation tests:',check_precision())
    print('Exhaustive and sampled logarithmic-derivative tests:',check_log())
    n=0
    for p,q in [(3,4),(3,2),(3,8),(5,2),(5,4),(5,11),(7,2)]:
        m=p**residue(q,p)[1]
        for N in sorted({2,3,m,m+1,m+2}):
            check_blocks(p,q,N)
            n+=1
    print('Central lift tests by linear algebra:',n)
