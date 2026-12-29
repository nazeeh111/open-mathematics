"""Enumerate all words on the F5* cube for t=1, m=2 with reduced total degree <=4 and weight 1..15.
No use of the graph lemma. Permute a cubic variable to the front (the elementary
footprint bound excludes all exponents <=2). Scale the other variables and the word,
and swap the other variables when necessary, to obtain one of the three L's below.
All computations are over F5.
"""
from collections import Counter, defaultdict
from itertools import combinations, product, permutations

G = range(1, 5)
F = range(5)
ZZ = tuple(product(G, repeat=2))
fibs = {}
for l,q,r in product(F, repeat=3):
    values = []
    for a in F:
        supp = tuple(u for u in G if (l*u**3+q*u*u+r*u+a) % 5)
        values.append((len(supp),a,supp))
    fibs[l,q,r] = sorted(values)

# Precompute by brute force all possible (l,q,r) at a singleton (or empty) fiber.
# A change in r from the preferred value costs at least one extra point, including
# when no r can realize the lower bound. At most three such changes can occur.
preferred = {}
for l,q in product(F, repeat=2):
    cheap = [r for r in F if fibs[l,q,r][0][0] == int(l!=0)]
    assert len(cheap) <= 1
    preferred[l,q] = cheap[0] if cheap else 0
    for r in F:
        assert fibs[l,q,r][0][0] >= int(l!=0) + int(preferred[l,q]!=r)

# Extract coefficients by interpolating 4x4 arrays. 16=1 in F5.
def forbidden(d):
    return [tuple((x**(4-a)*y**(4-b))%5 for x,y in ZZ)
            for a,b in product(range(4),repeat=2) if a+b>d]
def coeffs(word, rows):
    return tuple(sum(x*y for x,y in zip(row,word))%5 for row in rows)
check3,check4 = forbidden(3),forbidden(4)
assert len(check3)==6 and len(check4)==3
errors = defaultdict(list)
for length in range(4):
    for pos in combinations(range(16),length):
        for vals in product(G,repeat=length):
            e = tuple(zip(pos,vals))
            key = tuple((-sum(row[i]*v for i,v in e))%5 for row in check3)
            errors[key].append(e)
assert sum(map(len,errors.values())) == 37825

# Exhaust all admissible constants independently on each fiber subject to a
# remaining weight budget, then use degree-four interpolation checks on T.
def constants(opts):
    mins = [0]*17
    for i in range(15,-1,-1):
        mins[i]=mins[i+1]+opts[i][0][0]
    cur=[0]*16
    sups=[None]*16
    def go(i,cost):
        if i==16:
            if coeffs(cur,check4)==(0,0,0):
                yield cost,tuple(sups),tuple(cur)
            return
        for size,value,supp in opts[i]:
            if cost+size+mins[i+1]>15:
                break
            cur[i]=value
            sups[i]=supp
            yield from go(i+1,cost+size)
    if mins[0]<=15:
        yield from go(0,0)

def quadratics():
    for a,b,c,d,e,f in product(F, repeat=6):
        yield tuple((a+b*x+c*y+d*x*x+e*x*y+f*y*y)%5 for x,y in ZZ)
def affine_maps(L):
    for a,b,c in product(F,repeat=3):
        U=tuple((a+b*x+c*y)%5 for x,y in ZZ)
        if all(u or not l for u,l in zip(U,L)):
            yield tuple((u,) if l else () for u,l in zip(U,L))

words=set()
for name,fun in [('1+x',lambda x,y:1+x),('x+y',lambda x,y:x+y),('1+x+y',lambda x,y:1+x+y)]:
    L=tuple(fun(x,y)%5 for x,y in ZZ)
    assert sum(bool(x) for x in L)>=12
    allowed=set(affine_maps(L))
    histogram=Counter()
    supports=set()
    nqr=0
    for Q in quadratics():
        if sum(min(fibs[l,q,r][0][0] for r in F) for l,q in zip(L,Q))>15:
            continue
        R0=[preferred[l,q] for l,q in zip(L,Q)]
        for err in errors.get(coeffs(R0,check3),()):
            R=R0.copy()
            for idx,v in err:
                R[idx]=(R[idx]+v)%5
            assert coeffs(R,check3)==(0,)*6
            nqr+=1
            opts=[fibs[l,q,r] for l,q,r in zip(L,Q,R)]
            for cost,supp,T in constants(opts):
                assert supp in allowed, (L,Q,R,T,cost,supp)
                supports.add(supp)
                histogram[cost]+=1
                # Undo the scalar, permutation and z-coordinate normalizations,
                # deduplicating the resulting functions as sparse tuples.
                sparse=[((u,x,y), (l*u**3+q*u*u+r*u+a)%5)
                        for (x,y),uset,l,q,r,a in zip(ZZ,supp,L,Q,R,T)
                        for u in uset]
                assert len(sparse)==cost
                for perm in permutations(range(3)):
                    for cx,cy,scale in product(G,repeat=3):
                        def moved(pt):
                            u,x,y=pt
                            z=(u,(cx*x)%5,(cy*y)%5)
                            return tuple(z[i] for i in perm)
                        word=tuple(sorted((moved(pt),(v*scale)%5) for pt,v in sparse))
                        words.add(word)
    assert supports==allowed
    assert sum(histogram.values())==len(supports)
    print('L=',name,'quadratics=15625','candidate Q,R pairs=',nqr,
          'weights:word counts=',dict(sorted(histogram.items())),'affine graphs=',len(allowed))

totals=Counter(map(len,words))
supports={tuple(pt for pt,val in word) for word in words}
print('All words by weight',dict(sorted(totals.items())),'all supports',dict(sorted(Counter(map(len,supports)).items())))
assert totals=={12:1408,13:1792}
assert Counter(map(len,supports))=={12:352,13:448}
