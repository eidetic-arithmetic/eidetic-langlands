"""Part XII. Python 3.10+, standard library. Work on V after suppressing
the equal central copies of each input. No large group enumeration.
"""
from itertools import product, combinations
from random import Random


def test(p, s, equal):
    size = p**s
    els = range(size)
    digits = [tuple((x//(p**i)) % p for i in range(s)) for x in els]
    def encode(a):
        return sum((x % p)*p**i for i,x in enumerate(a))

    def add(a,b):
        if not equal:
            return (a+b) % size
        return encode(x+y for x,y in zip(digits[a],digits[b]))

    def mul(a,b):
        if not equal:
            return (a*b) % size
        return encode(sum(digits[a][i]*digits[b][k-i] for i in range(k+1))
                      for k in range(s))

    neg = [next(b for b in els if not add(a,b)) for a in els]
    def minor(x,y,z,t):
        return add(mul(x,t),neg[mul(y,z)])

    def wedge(u,v):
        return tuple(minor(u[i],u[j],v[i],v[j]) for i,j in pairs)

    pairs = list(combinations(range(3),2))
    vec = list(product(els, repeat=3))
    Random(20).shuffle(vec)
    idx = {v:i for i,v in enumerate(vec)}
    zero = idx[0,0,0]
    # Additive characters, independently of any R-linear pairing.
    # A character has conductor k if it first kills pi^k W.
    def component(a,b):
        if not equal:
            return a*b % size
        return sum(x*y for x,y in zip(digits[a],digits[b])) % p
    char = [[component(a,b) for b in els] for a in els]
    modulus = p if equal else size
    def value(u,v):
        return sum(char[x][y] for x,y in zip(u,v)) % modulus
    def conductor(u):
        return next(k for k in range(s+1)
                    if all(char[x][b]==0 for x in u for b in range(0,size,p**k)))
    levels = [[u for u in vec if conductor(u)==k] for k in range(s+1)]
    top = levels[-1]
    mask = []
    for w in vec:
        t = max(i for i in range(s+1) if all(x % p**i == 0 for x in w))
        total = 0
        for k,chars in enumerate(levels):
            total += sum(value(u,w)==0 for u in chars)
            expected = p**(3*k-(int(k>t) if equal else max(k-t,0)))
            assert total == expected
        mask.append(sum(1 << i for i,u in enumerate(top) if value(u,w)==0))
    # Exhaustively compare implication of max-conductor failures against
    # additive cyclic subgroup membership in W, even for unrelated wedges.
    for i,w in enumerate(vec):
        cyclic = set()
        v = (0,0,0)
        while v not in cyclic:
            cyclic.add(v)
            v = tuple(add(x,y) for x,y in zip(v,w))
        for j,v in enumerate(vec):
            assert (mask[i] & mask[j] == mask[i]) == (v in cyclic)
    wedge_id = [[idx[wedge(a,b)] for b in vec] for a in vec]
    def implies(x,y,z):
        left = mask[wedge_id[x][y]]
        return left & mask[wedge_id[x][z]] == left

    # From here through construction of the operation tables, use only
    # anonymous input identifiers and that one Boolean predicate.
    points,lines,tables,units = reconstruct(len(vec),implies)
    assert len(points)==len(lines)==(p*p+p+1)*p**(2*(s-1))
    # Compare to the original ring only after recovering both tables.
    a,b,o_id = units
    origin = vec[o_id]
    # The affine chart's unit need not have the chosen vector representative.
    # Instead calculate the projective points [origin + t*direction] with
    # direction normalized so the recovered 1 has parameter 1.
    def multiples(v):
        return frozenset(idx[tuple(mul(i,x) for x in v)] for i in els)
    direction = next(d for d in b
                     if multiples(tuple(add(x,y) for x,y in zip(origin,vec[d])))==a)
    axes = [multiples(tuple(add(x,mul(i,y)) for x,y in zip(origin,vec[direction])))
            for i in els]
    assert len(set(axes)) == size
    for i,j in product(els,repeat=2):
        assert tables[axes[i],axes[j]] == (axes[add(i,j)],axes[mul(i,j)])
    print(p,s,'equal' if equal else 'mixed',len(vec)**2,'implications,',
          len(points),'points,',len(tables),'ring pairs')
    assert zero in next(iter(points))
    return len(vec)**2


def reconstruct(n, implies):
    ids = range(n)
    sets = [frozenset(y for y in ids if implies(x,x,y)) for x in ids]
    central = frozenset(i for i in ids if len(sets[i])==n)
    least = min(map(len,sets))
    reps = {c:i for i,c in enumerate(sets) if len(c)==least}
    points = list(reps)

    def distant(a,b):
        return a & b == central
    def line(a,b):
        assert distant(a,b)
        x = reps[a]
        return frozenset(c for c,z in reps.items() if any(implies(x,y,z) for y in b))

    lines = set()
    for a,b in combinations(points,2):
        if distant(a,b) and not any(a in l and b in l for l in lines):
            lines.add(line(a,b))
    h = next(iter(lines))
    affine = {a for a in points if all(distant(a,d) for d in h)}
    o = next(iter(affine))
    hor,ver = next((a,b) for a,b in combinations(h,2) if distant(a,b))
    axis = line(o,hor) & affine
    other = line(o,ver) & affine
    one = next(a for a in axis if distant(a,o))
    unit = next(a for a in other if distant(a,o))
    def meet(l,m):
        r, = l & m
        return r
    def grid(a,b):
        return meet(line(a,ver),line(b,hor))
    diagonal = line(o,grid(one,unit))
    slope = meet(diagonal,h)
    transfer = {a:meet(other,line(meet(diagonal,line(a,ver)),hor)) for a in axis}
    back = {v:k for k,v in transfer.items()}
    tables = {}
    for a,b in product(axis,repeat=2):
        t = meet(line(a,slope),line(transfer[b],hor))
        u = meet(line(o,grid(one,transfer[b])),line(a,ver))
        tables[a,b] = meet(axis,line(t,ver)),back[meet(other,line(u,hor))]
    return points,lines,tables,(one,hor,reps[o])


def matrix_check(p,s,trials):
    """Directly commute two matrices in K_s/K_{3s} over Z/p^{3s}."""
    r = p**s
    modulus = r**3
    def mat(a):
        return (1+r*a[0],r*a[1],r*a[2],1+r*a[3])
    def multiply(x,y):
        a,b,c,d = x
        f,g,h,i = y
        return tuple(v%modulus for v in (a*f+b*h,a*g+b*i,c*f+d*h,c*g+d*i))
    def inverse(x):
        a,b,c,d = x
        invdet = pow(a*d-b*c,-1,modulus)
        return tuple(v*invdet%modulus for v in (d,-b,-c,a))
    rng = Random(26)
    if trials:
        pairs = (tuple(rng.randrange(r*r) for _ in range(8)) for _ in range(trials))
    else:
        pairs = product(range(r*r),repeat=8)
    count = 0
    for a,b,c,d,f,g,h,i in pairs:
        x,y = mat((a,b,c,d)),mat((f,g,h,i))
        com = multiply(multiply(x,y),inverse(multiply(y,x)))
        u,v,w = (a-d)*g-(f-i)*b,(a-d)*h-(f-i)*c,b*h-c*g
        assert com == tuple(n%modulus for n in mat((r*w,r*u,-r*v,-r*w)))
        count += 1
    return count


def ramified(unit):
    # (Z/25)[t]/(t^2-5*unit,5t) represents the length-three example.
    elems = list(product(range(25),range(5)))
    return sum(((a*a+5*unit*b*b)%25,2*a*b%5)==(5,0) for a,b in elems)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print('Matrix commutators',matrix_check(2,1,0)+matrix_check(2,2,4096)+matrix_check(3,2,4096))
    cases = [(2,1,True),(3,1,True),(2,2,True),(2,2,False),
             (2,3,True),(2,3,False)]
    print('Implication checks',sum(test(*args) for args in cases))
    assert (ramified(1),ramified(2)) == (10,0)
    print('Solutions of u^2=5 at depth three:',ramified(1),ramified(2))
