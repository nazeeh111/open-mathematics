"""Finite checks for two concrete spaces in the matching appendix."""
from itertools import combinations

def span(rows):
    s = {0}
    for r in rows:
        s |= {x ^ r for x in s}
    return s

def product(x,y):
    return (((x & EVEN) & (y >> 1)) ^ ((y & EVEN) & (x >> 1))).bit_count() % 2

def parity(x):
    return sum(bool(x & b) for b in sites) % 2

def positives(s):
    return s - {0}

def one(s):
    a, = positives(s)
    return a

def test(rows,n):
    global sites, EVEN
    sites = [3 << (2*i) for i in range(n)]
    EVEN = sum(sites)//3
    H = span(rows)
    U = {x for x in range(4**n) if all(not product(x,h) for h in rows)}
    assert H <= U
    k = len(rows)//2
    F = {sum(I):one({x for x in H if not (x & sum(I))})
         for I in combinations(sites,k) if len({x & sum(I) for x in H})==4**k}
    Z = {}
    for I in combinations(sites,k+1):
        mask = sum(I)
        if len({x & mask for x in H}) < len(H):
            continue
        z = one({x for x in U if not (x & ~mask)})
        v, = [x for x in H if x & mask == z]
        t = 0
        for b in I:
            if z & b:
                t ^= F[mask ^ b]
        assert t == v
        Z[mask] = (z,v)
    assert span(F.values())==H and span(z for z,v in Z.values())==U
    if H==U:
        assert all(F[sum(sites)^mask] == z == v for mask,(z,v) in Z.items())
    funcs = {tuple(product(a,x) for x in rows):a for a in range(4**n)}
    masks = span(sites)
    cosets = {min(q ^ y for y in H) for q in U}
    misses = 0
    for a in funcs.values():
        failed = []
        for q in cosets:
            soluble = any(all(product((q ^ y) & mask ^ a, x)==0 for x in rows)
                          for mask in masks for y in H)
            criterion = (any(not product(a,w) for w in F.values()) or
                         any(product(a,v)==product(q,z) for z,v in Z.values()))
            if not soluble:
                failed.append(q)
                assert not criterion
                assert all(parity(z)^product(q,z)==1 for z,v in Z.values())
                if all(product(a,w)==parity(w) for w in H):
                    assert all(not parity(z) and (q ^ z) not in H
                               for z,v in Z.values() if z not in H)
        if H == U and all(product(a,w) for w in F.values()):
            assert all(product(a,w)==parity(w) for w in H)
        assert len(failed)<=1
        misses += len(failed)
    assert len(funcs)*len(cosets) == 32 and misses == {4: 0, 5: 1}[n]
    print(n, 'sites, list lengths',len(F),len(Z), 'functional/coset cases',len(funcs)*len(cosets),'failures of affine solvability',misses)

# Four sites with coordinates (b,c), (a,c), (a,b), (a+b,a+c).
test([0b11010100,0b01100001,0b10001010],4)
# Five sites with coordinates (a_i, a_{i-1}+a_{i+1}) on a cyclic index set.
test([(1 << (2*i)) | (2 << (2*((i-1)%5))) | (2 << (2*((i+1)%5)))
      for i in range(5)],5)
