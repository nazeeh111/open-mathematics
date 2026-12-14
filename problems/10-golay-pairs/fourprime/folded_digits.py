"""Independent check. Run with python3 -B folded_digits.py.
Sign rows use bit i = 1 for a negative entry in position i (zero based).
Uses just the two indicated tables, and imports only the standard library.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, groupby
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

ROOT = Path(__file__).resolve().parent.parent
D = {2,4,6,14,16,20,21,28,34,50,58,66,70}
D0 = {2,4,6,12,14,16,20,28,34,74}
D1 = D0 | {8,32,40,56,68}
W0 = [{i} for i in (2,4,14,20,28,34)] + [
    {6,22,30}, {16,18,24}, {3,12,21,27,36}, {10,26,42,58,74}]
W1 = W0 + [{i} for i in (8,40,56,68)] + [{32,48,60}]
PROFILE = {4,12,20,28,36}

def indices(v):
    while v:
        low = v & -v
        yield low.bit_length() - 1
        v ^= low

def mask(positions):
    return sum(1 << i for i in positions)

def rev(v,n):
    return int(f"{v:0{n}b}"[::-1], 2)

def table(suffix, digest):
    name = f"length164/certified/signs{suffix}.tsv"
    data = (ROOT/name).read_bytes()
    assert sha256(data).hexdigest() == digest
    return [(int(u,16),int(v,16)) for _,u,v,_ in
            (line.split() for line in data.decode().splitlines())]

def lags(x,y,n):
    # The literal range 0 <= i < n-d. Each mismatch subtracts two.
    return [2*(n-d) - 2*sum(((a ^ (a >> d)) & ((1 << (n-d))-1)).bit_count()
                            for a in (x,y)) for d in range(n)]

def digit(L,M):
    assert all(x % M == 0 for x in L[1:])
    return mask(d for d in range(1,len(L)) if L[d] % (2*M))

def basis(columns):
    # The mutable output also carries preimages in the original columns.
    pivots, relations = {}, []
    def reduce(v,k=0):
        while v:
            pair = pivots.get(v.bit_length())
            if pair is None:
                break
            v ^= pair[0]
            k ^= pair[1]
        return v,k
    for j,v in enumerate(columns):
        w,k = reduce(v,1 << j)
        if w:
            pivots[w.bit_length()] = w,k
        else:
            relations.append(k)
    return len(pivots), relations, reduce

def span(g):
    points = [0]
    for v in g:
        points += [x^v for x in points]
    return points

def combine(g,w):
    out = 0
    for j in indices(w):
        out ^= g[j]
    return out

def regular(s,n):
    return len({len(list(group)) for _,group in groupby(f"{s:0{n}b}")}) == 1

class Lags:
    """Pack the original X, reverse(X), Y, reverse(Y) as signed base-B words.
    A single exact convolution pair gives all nonwrapping lag sums.
    """
    def __init__(self,n):
        b = (4*n).bit_length()
        assert 2*n < (1 << (b-1))
        self.n, self.b = n,b
        self.all = (1 << n) - 1
        self.space = lambda w: sum(1 << (b*j) for j in indices(w))
        self.ones = self.space(self.all)
        self.keep = self.ones >> b
        self.half = 1 << (b-1)
        self.bias = self.space((1 << (2*n-1)) - 1) * self.half
        self.paired = [(1 << i) | (1 << (n-1-i)) for i in range(n//2)]
        self.moves = [self.space(t) for t in self.paired]

    def setup(self,s,t):
        # X in the first half is free. Initially all +1. The two masks
        # determine Y on both halves and X on the other half.
        n = self.n
        assert s & t & 1 and s ^ rev(s,n) == t ^ rev(t,n) == self.all
        left = (1 << (n//2)) - 1
        y = (left & ~s) | rev(left & ~t,n)
        x = y ^ (self.all ^ s)
        assert x & left == 0 and x ^ rev(y,n) == (self.all ^ t)
        self.x, self.y = x,y
        self.p, self.q, self.r, self.u = map(
            self.space, (x,rev(x,n),y,rev(y,n)))

    def packed(self,m):
        a = self.ones
        return (((a-2*(self.p^m))*(a-2*(self.q^m))
                 + (a-2*(self.r^m))*(a-2*(self.u^m)) + self.bias)
                >> (self.n*self.b))

    def solve(self):
        zero = self.packed(0)
        assert not zero & (7*self.keep)
        target = (zero >> 3) & self.keep
        cols = [target ^ ((self.packed(m) >> 3) & self.keep) for m in self.moves]
        _, directions, reduce = basis(cols)
        residue, seed = reduce(target)
        if residue:
            return None
        return seed,directions

    def direct(self,v):
        flip = combine(self.paired,v)
        x,y = self.x ^ flip,self.y ^ flip
        L = lags(x,y,self.n)
        assert self.packed(self.space(flip)) == sum(
            (L[d]+self.half) << (self.b*(d-1)) for d in range(1,self.n))
        return x,y,L

def check_82(ordered):
    seq = Lags(82)
    signatures, evaluated, witnesses = {}, [], {}
    total = 0
    dimensions = Counter()
    example = None
    for s,t in sorted(ordered):
        seq.setup(s,t)
        solution = seq.solve()
        if solution is None:
            continue
        z,g = solution
        f = len(g)
        total += 1 << f
        def probe(u):
            x,y,L = seq.direct(u)
            a = digit(L,16)
            evaluated.append(a)
            return a
        a0 = probe(z)
        ag = [probe(z ^ e) ^ a0 for e in g]
        for i,j in combinations(range(f),2):
            assert probe(z ^ g[i] ^ g[j]) == a0 ^ ag[i] ^ ag[j]
        rank = basis(ag)[0]
        dimensions[f,rank] += 1
        # Verify ALL 16-modular signs on the original rows too. Each packed
        # image gives the original lag digits at uniformly spaced positions.
        zz = combine(seq.moves,z)
        gg = [combine(seq.moves,e) for e in g]
        left = span(gg[:f//2])
        right = span(gg[f//2:])
        observed = Counter()
        result = {}
        for i,first in enumerate(left):
            m = zz ^ first
            for j,second in enumerate(right):
                word = seq.packed(m ^ second)
                assert not word & (15*seq.keep)
                a = (word >> 4) & seq.keep
                observed[a] += 1
                result[a] = i | (j << (f//2))
        expected = {a0}
        for direction in ag:
            expected |= {current ^ direction for current in expected}
        assert len(observed) == len(expected) == 1 << rank
        assert set(observed.values()) == {1 << (f-rank)}
        for a in expected:
            packed_a = seq.space(a >> 1)
            loc = result[packed_a]
            x,y,L = seq.direct(z ^ combine(g,loc))
            assert digit(L,16) == a
            assert a & mask(D0) and (a & mask(D)).bit_count() % 2
            assert a & 1 == 0
            if L[21] and example is None:
                alt = mask(range(1,82,2))
                other = lags(x ^ alt,y ^ alt,82)
                assert other[21] == -L[21] and digit(other,16) == a
                example = hex(x),hex(y),L[21],other[21],sum(L[d] for d in D),sum(other[d] for d in D)
            witnesses[a] = x,y
        signatures[s,t] = expected
        print("82",hex(s),hex(t),"free bits",f,"image dimension",rank)
    assert len(signatures) == 8
    assert all(signatures[t,s] == sig for (s,t),sig in signatures.items())
    assert dimensions == Counter({(3,0):2,(4,1):2,(16,13):2,(21,9):2})
    assert total == 4325424 and len(witnesses) == 8706 and len(evaluated) == 774
    print("82 normalized",total,"digits",len(witnesses),"evaluation rows",len(evaluated))
    print("Alternating multiplier example (X-, Y-, L21 before/after, D sums before/after)",example)
    return witnesses,evaluated


def linear_test(A,all_digits):
    assert basis(A)[0] == basis([a | 1 for a in A])[0] == 26
    assert basis(all_digits)[0] == basis([a | 1 for a in all_digits])[0] == 26
    cols = [mask(i for i,row in enumerate(A) if row & (1 << d)) for d in range(1,82)]
    fullcols = [mask(i for i,row in enumerate(all_digits) if row & (1 << d))
                for d in range(1,82)]
    first = {}
    for d,c in enumerate(cols,1):
        if c:
            first.setdefault(c,d)
    assert len(first) == len(set(fullcols)-{0}) == 33
    assert basis(first)[0] == 26
    # Split positions into 16 and 17, index subset sums from the first half.
    C = list(first)
    def subsets(items):
        sums = span(items)
        for index,w in enumerate(sums):
            yield index,w
    lookup = {}
    for i,value in subsets(C[:16]):
        lookup.setdefault(value,[]).append(i)
    rhs = (1 << len(A)) - 1
    plans = []
    for j,value in subsets(C[16:]):
        for i in lookup.get(value^rhs,[]):
            selected = mask(first[C[k]] for k in indices(i | (j << 16)))
            assert all((a & selected).bit_count() % 2 for a in all_digits)
            plans.append(selected)
    counts = Counter(p.bit_count() for p in plans)
    print("rank 26 both, distinct nonzero 33, first copies", list(first.values()))
    print("valid compressed D, by weight",sorted(counts.items()))
    print("D uses first copies:",mask(D) in plans)
    assert len(plans) == len(set(plans)) == 128 and min(counts) == len(D) == 13
    assert counts[13] == 1 and mask(D) in plans
    assert all((a & mask(D)).bit_count() % 2 for a in all_digits)

def weighted(L):
    return 2*L[20] + L[52]+L[60]+L[72] - sum(L[d] for d in (10,22,28,34,48,62))

def check_nonregular(ordered):
    seq = Lags(164)
    signs, good32 = set(),set()
    dimensions, distribution, stronger = Counter(), Counter(), Counter()
    alt = mask(range(1,164,2))
    profile = [328] + [(32*(-1)**(d//4)*(10-d//4) if d%4==0 and d<40 else 0)
                     for d in range(1,164)]
    for s,t in sorted(ordered):
        assert not regular(s,164) and not regular(t,164)
        seq.setup(s,t)
        solution = seq.solve()
        if solution is None:
            continue
        z,g = solution
        dimensions[len(g)] += 1
        for v in span(g):
            x,y,L = seq.direct(z ^ v)
            assert all(u%16 == 0 for u in L[1:])
            assert any(L[d]%64 for d in D1)
            stronger[any(L[d]%32 for d in D1)] += 1
            distribution[weighted(L)] += 1
            assert weighted(L)%64 == 32
            if all(u%32 == 0 for u in L[1:]):
                good32.add((x,y))
                assert digit(L,32) == mask(PROFILE) and L == profile
                assert all(sum(L[k*d] for d in D)%64 == 32 for k in (1,2))
            for u in (0,alt):
                for b in (0,seq.all):
                    p,q = x^u,y^u^b
                    assert (p,q) not in signs
                    signs.add((p,q))
                    new = lags(p,q,164)
                    assert new == [(-1 if u and d%2 else 1)*L[d] for d in range(164)]
                    assert weighted(new) == weighted(L) and any(new[d]%64 for d in D1)
    print("164 parity dimensions",sorted(dimensions.items()),"signs",len(signs)//4,
          "pass 32", len(good32))
    print("weighted",sorted(distribution.items()),"D1 hits earlier digit",stronger)
    assert dimensions == Counter({3:4,4:20,5:2})
    assert len(signs)==1664 and len(good32)==16
    assert distribution == Counter({-224:16,-160:16,-96:48,-32:240,32:80,160:16})
    return mask(PROFILE)

def check_regular(short,extra,A):
    long = {}
    overlap = 0
    expanded = lambda row: mask(2*d for d in indices(row))
    for a,(x,y) in short.items():
        # Realize both embeddings as original binary rows and check all lags.
        z = rev(y,82)
        for mult,p,q,expected in [(1,x | (z << 82), ((1 << 82)-1) << 82, a),
                                  (2,expanded(x) | (expanded(z) << 1),
                                   mask(range(1,164,2)),expanded(a))]:
            sums = lags(p,p^q,164)
            row = digit(sums,32)
            assert expected == row and row & mask(D1)
            assert sum(sums[mult*d] for d in D)%64 == 32
            if row in long:
                overlap += 1
            long[row] = (p,p^q)
    regular_rows = list(long)
    samples = A + [expanded(a) for a in A]
    assert all(a in long for a in samples)
    assert all(a & mask(D1) for a in long)
    rank = basis(regular_rows)[0]
    augmented = basis([v | 1 for v in regular_rows])[0]
    assert augmented == rank + 1
    print("164 regular digits",len(long),"overlap",overlap,
          "rank and augmented rank",rank,augmented)
    sample_rank,relations,_ = basis(samples)
    assert sample_rank == rank and basis([v | 1 for v in samples])[0] == augmented
    odd = min((r for r in relations if r.bit_count()%2),key=int.bit_count)
    assert combine(samples,odd) == 0
    print("odd dependency on samples", [list(indices(samples[i])) for i in indices(odd)])
    assert extra in long and extra & mask(D1)
    x,y = long[extra]
    assert digit(lags(x,y,164),32) == extra
    print("Regular realization of the nonregular digit vector",hex(x),hex(y))
    assert len(set(long)|{extra}) == 17408
    print("164 total distinct digits",len(set(long)|{extra}))
    print("164 ordered pairs (via counting premise)",8*4*4325424+4*16)
    return long

def disjoint(witnesses,sets,n):
    used = set()
    for support in sets:
        assert not (used & support)
        used |= support
        x,y = witnesses[mask(support)]
        assert digit(lags(x,y,n),16 if n == 82 else 32) == mask(support)
        print(n,"witness",sorted(support),hex(x),hex(y))

def main():
    short = table("82","6555e3f2ab181b153f494dde61bafc00cee86b4c6de397435ba6561f6d9e770d")
    large = table("","68ae69bb9d90ae19100039eaca1847b60e999c9c6b23822be39db84744fcde69")
    assert len(short) == len(set(short)) == 76 and all((s,t) in short for t,s in short)
    ordered = set(large) | {(t,s) for s,t in large}
    assert len(large) == len(set(large)) == 2635 and len(ordered) == 5258
    witnesses,A = check_82(short)
    linear_test(A,list(witnesses))
    extra = check_nonregular(ordered)
    long = check_regular(witnesses,extra,A)
    disjoint(witnesses,W0,82)
    disjoint(long,W1,164)
    print("Complete.")

if __name__ == "__main__":
    main()
