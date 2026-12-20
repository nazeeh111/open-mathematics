"""Ordinary distances, parity, terminal indices and interacting swaps."""
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def distance(p,s):
    return sum(abs(u-v) for u,v in zip(p,p[s:]+p[:s]))


def all_small():
    # Translation of the arguments allows p(0)=0.
    total = 0
    for n in range(1,10):
        for q in permutations(range(1,n)):
            p = (0,) + q
            ds = [distance(p,s) for s in range(1,n)]
            assert sum(ds)*3 == n**3-n and not any(d%2 for d in ds)
            if n%2 == 0:
                assert ds[n//2-1]%4 == n%4
            if n%3 == 1:
                low = (n*n+n-2)//3
                attained = 9*n*sum(abs(3*d-n*(n+1)) for d in ds) == 24*n*(n-1)
                assert attained == all(d in {low,low+2} for d in ds)
                if attained:
                    assert ds.count(low+2) == (n-1)//3
                    if n%2 == 0:
                        assert ds[n//2-1] == low+2
            total += 1
    print(f"{total} cyclic rank permutations normalized at zero checked")


def reserve(n,S,rng):
    D = {u%n for s in S for u in (s,-s)}
    diff = {(s-t)%n for s in D for t in D}
    def orbit(x):
        return {x%n,(-x)%n}
    def nb(x):
        return {(x+s)%n for s in D}
    h = len(S)
    J = 30*h
    T, N, marks, pairs = set(), set(), set(), []
    candidates = list(range(1,n//2))
    rng.shuffle(candidates)
    for j in range(J):
        s = S[j//4] if j<4*h else None
        for v in candidates:
            if (2*v)%n in D|diff or v in T|N:
                continue
            cloud = nb(v)|nb(-v)
            M = orbit(v+s) if s else set()
            if cloud & marks or M & N:
                continue
            assert len(nb(v)) == len(D) and len(cloud) == 2*len(D)
            T |= orbit(v)
            marks |= M
            N |= cloud
            pairs.append(v)
            break
        else:
            raise ValueError("trial placement exhausted")
    assert not T & N and len(T)==2*J
    assert all(not (nb(x)&T) for x in T)
    sides = {}
    for v in sorted(N):
        if v in sides:
            continue
        sides[v] = rng.randrange(2)
        sides[-v % n] = sides[v] ^ (v in marks)
    lo, hi = [],[]
    for v in range(n):
        if v not in T:
            (lo if sides.get(v,rng.randrange(2)) else hi).append(v)
    rng.shuffle(lo)
    rng.shuffle(hi)
    p = [-1]*n
    for i,v in enumerate(lo):p[v]=i
    for i,v in enumerate(hi):p[v]=len(lo)+2*J+i
    def count(v,s):
        return sum(sides[y] for y in {(v+s)%n,(v-s)%n})
    for j,v in enumerate(pairs):
        a = [count(v,s)-count(-v,s) for s in S]
        want = [(-1)**(j%2) if j//4==k else 0 for k in range(h)]
        if a!=want:
            assert [-x for x in a]==want
            pairs[j] = -v % n

    def make(z):
        idx, used = [],set()
        for value in z:
            first = 1 if value != 1 else -1
            for term in (first,value-first):
                assert term != 0 and abs(term)<=J//3+1
                a,b = next((i,i-term) for i in range(J)
                           if 0<=i-term<J and i not in used and i-term not in used)
                idx.extend([a,b])
                used.update([a,b])
        idx.extend(sorted(set(range(J))-used))
        y = p.copy()
        for v,i in zip(pairs,idx):
            y[v] = len(lo)+i
            y[-v % n] = len(lo)+2*J-1-i
        assert sorted(y)==list(range(n))
        return y

    origin = make([0]*h)
    probes = list(product((-J//3,0,J//3),repeat=h))
    probes.extend([[rng.randint(-J//3,J//3) for _ in S] for _ in range(24)])
    for z in probes:
        y = make(z)
        for s,d in zip(S,z):
            assert distance(y,s)-distance(origin,s)==(4 if 2*s==n else 2)*d
    print(f"order {n}, shifts {S}, {len(probes)} exact corrections including cube boundaries")


def interaction():
    # A real set of touching stage pairs, including an antipodal pair of vertices.
    n = 16
    pairs = [(0,8),(1,5),(3,9),(11,12)]
    p = [5,6,15,2,14,7,10,11,9,4,8,0,3,1,13,12]
    assert sorted(p)==list(range(n))
    A = {x for pair in pairs for x in pair}
    states = list(product([0,1],repeat=4))
    def ranks(bits):
        z = p.copy()
        for bit,(a,b) in zip(bits,pairs):
            if bit:z[a],z[b]=z[b],z[a]
        return z
    current = [v for a in pairs[:2] for v in a]
    nonzero = False
    for s in range(1,n//2+1):
        edges = {tuple(sorted((i,(i+s)%n))) for i in range(n)}
        def X(bits,outside=False):
            y = ranks(bits)
            return Fraction(sum(abs(y[a]-y[b]) for a,b in edges
                                if not outside or a not in A or b not in A), 2)
        for bits in states:
            assert X(bits)*(4 if 2*s==n else 2) == distance(ranks(bits),s)
        u = X((0,0,0,0),True)
        gains = [X([int(k==j) for k in range(4)],True)-u for j in (0,1)]
        before = sum(map(X,states))/len(states)
        budget = Fraction(0)
        for v in current:
            gap = next(abs(p[a]-p[b]) for a,b in pairs if v in (a,b))
            budget += Fraction(gap*sum(v in e and set(e)<=A for e in edges),2)
        for choice in product([0,1],repeat=2):
            after = sum(X(bits) for bits in states if bits[:2]==choice)/4
            outside = sum(g*(2*k-1) for g,k in zip(gains,choice))/2
            error = after-before-outside
            assert abs(error)<=budget
            nonzero |= bool(error)
    assert nonzero
    print("conditional change bounded for all 8 shifts with nonzero interactions")


if __name__=="__main__":
    all_small()
    interaction()
    rng = Random(260308322)
    for n,S in [(997,[1]),(1204,[602]),(2401,[1,2,3]),(3010,[7,43,215,1505]),
                (3600,[1,600,1200,1800])]:
        reserve(n,S,rng)
