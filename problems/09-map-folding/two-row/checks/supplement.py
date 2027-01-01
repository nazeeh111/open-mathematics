"""Verify the examples and every interval entry, including legal station choices."""
from functools import lru_cache
from itertools import product
from cubic import compass, boundary, station_pair, prefixes, caps
from check import labels


def verify_ranks(x, y, name):
    n = len(x)
    assert len(y) == n and sorted(x + y) == list(range(2*n))
    pages = [[], [], []]
    bits = []

    def add(a, b, p, even):
        bits.append('0' if (a < b) == even else '1')
        i, j = sorted((a, b))
        assert all((i < u < j) == (i < v < j) for u, v in pages[p])
        pages[p].append((i, j))

    for row, ranks in enumerate((x, y)):
        for i, a in enumerate(ranks):
            even = (i+row) % 2 == 0
            if i+1 < n:
                add(a, ranks[i+1], i % 2, even)
            if not row:
                add(a, y[i], 2, even)
    raw = ''.join(bits)
    assert compass(raw) == name, (name, compass(raw))
    assert station_pair(name) is not None
    lo, hi = zip(*(sorted(p) for p in zip(x, y)))

    def inside(i, j):
        return lo[i] < lo[j] and hi[j] < hi[i]

    splits = []
    for i in range(n-1):
        if hi[i] >= lo[i+1] and hi[i+1] >= lo[i]:
            continue
        for j in range(i%2, n-1, 2):
            if ((inside(i,j) and inside(i+1,j+1)) or
                    (inside(i+1,j) and inside(i,j+1))):
                splits.append((j,i))
    print(name,raw,'splits',splits)
    return raw, splits


def examples():
    assert verify_ranks([4,3,5,0,9],[1,2,6,7,8],'ENWS')[0]=='1110101111010'
    first, a = verify_ranks([9,2,5,6,7,4],[10,1,0,11,8,3],'NWNEN')
    second, b = verify_ranks([9,2,3,4,7,6],[10,1,0,11,8,5],'NWNEN')
    assert first == second and a == [(0,2),(4,2)] and b == [(0,2)]
    x, y = [1,18,9,14,13,12,15,8,19,0], [2,5,6,17,10,11,16,7,4,3]
    _, a = verify_ranks(x,y,'SENNENNWS')
    assert set(a)=={(0,8),(6,2),(5,3)}


# Literal subscript grammar, used independently of prefix sums and reflected indices.
@lru_cache(None)
def charges(w):
    if len(w) == 1:
        return {0} if w == 'C' else set()
    if not w:
        return set()
    S = set()
    if w[-1] in 'NS':
        for a in charges(w[:-1]):
            S.add(a+(1 if w[-1]=='N' else -1))
        if w[0]==w[-1] and 0 in charges(w[1:-1]):
            S.add(0)
    for k in range(1,len(w)-1):
        if w[k]=='R' and 0 in charges(w[k+1:]):
            S.update(charges(w[:k]))
        if w[-1]=='R' and 0 in charges(w[k:-1][::-1]):
            S.update(charges(w[:k]))
        if w[0]=='R' and any(-a in charges(w[k+1:]) for a in charges(w[1:k+1][::-1])):
            S.add(0)
    return S


@lru_cache(None)
def parts(w, floor):
    if w=='':
        return True
    if w[0] in 'NS' and parts(w[1:],floor):
        return True
    for k in range(2,len(w)+1):
        if not parts(w[k:],floor):
            continue
        if floor:
            if ((w[0]=='R' and 0 in charges(w[1:k])) or
                    (w[k-1]=='R' and 0 in charges(w[:k-1][::-1]))):
                return True
        else:
            if ((w[0]=='R' and charges(w[1:k][::-1])) or
                    (w[k-1]=='R' and charges(w[:k-1]))):
                return True
    return False


def literal(word):
    w = boundary(word)
    n = len(w)
    right = True
    answer = []
    for i in range(n):
        if w[i]=='R' and right:
            v = w[i+1:]+w[:i]
            for k,c in enumerate(v):
                if c=='R' and parts(v[:k],False) and parts(v[k+1:],True):
                    answer.append((i,(i+k+1)%n))
        if w[i] in 'CR':
            right = not right
    return answer


def all_caps(limit):
    count = 0
    for k in range(1,limit+1):
        for letters in product('NSCR', repeat=k):
            w = ''.join(letters)
            ch = charges(w)
            assert len(ch)<=1, (w,ch)
            a,b = caps(w,k)
            assert a[0][k]==bool(ch),w
            assert b[0][k]==bool(charges(w[::-1])),w
            if ch:
                assert ch == {-prefixes(w)[1][-1]}, w
            count += 1
    print('cap words', count, flush=True)


def decisions(limit):
    count = 0
    for k in range(limit):
        for letters in product('NESW', repeat=k):
            w = ''.join(letters)
            result = literal(w)
            assert station_pair(w)==(result[0] if result else None), (w,result)
            count+=1
    print('literal cuts, compass words',count,flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Do not disable assertions')
    examples()
    assert parts('NCNR',True)
    assert station_pair('ENEN')==(0,5)
    assert literal('ENWS')==[(7,5)]
    print('ENEN',literal('ENEN'),flush=True)
    all_caps(7)
    decisions(7)
