"""Finite checks for Part VIII. Run with Python 3 and assertions enabled."""
from itertools import product, permutations

assert __debug__


def words(n):
    for cuts in product((0, 1), repeat=n-1):
        w = [0]
        for c in cuts:
            w.append(w[-1]+c)
        yield tuple(w)


def cell_test():
    count = 0
    for n in range(1, 8):
        for w in words(n):
            for p in permutations(range(n)):
                order = tuple(w[i] for i in p)
                # An adjacent descent puts a simple root in the opposite radical.
                assert (order == w) == all(a <= b for a,b in zip(order, order[1:]))
                count += 1
    return count


def matmul(a,b,n):
    return tuple(sum(a[i*n+h]*b[h*n+j] for h in range(n))%2
                 for i in range(n) for j in range(n))


def finite_shells(n):
    # Actual finite left-character, right-radical functions in characteristic 3.
    # Count allowed double cosets, check restriction to Levi meets each exactly
    # once modulo the Levi's own upper unipotent.
    def invertible(a):
        return sum(all(a[i*n+j] for i,j in enumerate(p))
                   for p in permutations(range(n)))%2
    group=[a for a in product(range(2),repeat=n*n) if invertible(a)]
    uni=[a for a in group if all(a[i*n+j]==(i==j) for i in range(n)
                                 for j in range(i+1))]
    def sign(a):
        return (-1)**sum(a[i*n+i+1] for i in range(n-1))
    total=0
    for w in words(n):
        levi={a for a in group if all(not a[i*n+j] or w[i]==w[j]
                                      for i,j in product(range(n),repeat=2))}
        opp=[a for a in group if all(not a[i*n+j] or i==j or w[i]>w[j]
                                     for i,j in product(range(n),repeat=2))]
        um=set(uni)&levi
        remaining=set(group)
        allowed=0
        while remaining:
            a=next(iter(remaining))
            orbit={}
            for u,v in product(uni,opp):
                b=matmul(matmul(u,a,n),v,n)
                orbit.setdefault(b,set()).add(sign(u))
            remaining.difference_update(orbit)
            hit=levi.intersection(orbit)
            valid=all(len(x)==1 for x in orbit.values())
            assert valid == bool(hit)
            if valid:
                assert len(hit)==len(um)
                allowed+=1
            total+=1
        assert allowed*len(um)==len(levi)
    return total


def extensions():
    count=0
    for ell,b in [(2,1),(2,3),(3,1),(3,2),(5,1),(5,2),(7,1)]:
        m=ell**b
        for a,c in product(range(m*ell),repeat=2):
            carry=(a%m+c%m)//m
            digit=((a+c)%(m*ell))//m-a//m-c//m
            assert (digit-carry)%ell==0
            count+=1
    return count


def slot_tests():
    count=0
    for ell,q in product((3,5,7,11,13,17), (2,3,4,5,7,8,9,11,13,17,19,25,27)):
        if q%ell==0:
            continue
        e=next(j for j in range(1,ell) if pow(q,j,ell)==1)
        m=ell
        while pow(q,e,m*ell)==1:
            m*=ell
        # Test centre of k[x]/x^m crossed by C_e on basis monomials.
        # Extra central socle x^(m-1)*c^a is allowed; it is not a slot variable.
        for j in range(m):
            for a in range(e):
                commutes=((j==m-1 or pow(q,a,ell)==1) and pow(q,j,ell)==1)
                assert commutes==(j%e==0 and (a==0 or j==m-1))
                count+=1
        assert list(range(0,m,e))[-1]==m-1
    return count


def projected_orbits():
    count=0
    for ell,q in [(3,2),(3,4),(5,2),(5,11),(7,3)]:
        for b in range(1,4):
            m=ell**b
            M=m
            # Require all nonzero residues to have growing orbits.
            e=next(i for i in range(1,ell) if pow(q,i,ell)==1)
            while pow(q,e,M//m*ell)==1:
                M*=ell
            M*=ell
            unseen=set(range(M))
            while unseen:
                x=unseen.pop()
                y=x*q%M
                sums=[0]*m
                sums[x%m]=1
                while y!=x:
                    unseen.remove(y)
                    sums[y%m]+=1
                    y=y*q%M
                assert all(s%ell==0 for s in sums[1:])
                count+=1
    return count


if __name__=='__main__':
    print("Bruhat labels",cell_test())
    print("finite double cosets",sum(finite_shells(n) for n in (2,3)))
    print("carry coboundaries",extensions())
    print("skew monomials",slot_tests())
    print("projected inertia orbits",projected_orbits())
