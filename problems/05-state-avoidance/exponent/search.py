#!/usr/bin/env python3
"""Exact block paths for small binary automata, plus raw letter distance checks."""
from collections import deque
from itertools import product


def bits(x):
    while x:
        p = x & -x
        yield p.bit_length() - 1
        x ^= p


def take(x, row):
    y = 0
    for i in bits(x):
        y |= row[i]
    return y


def relations(rows):
    n = len(rows[0])
    forward, backward = [], []
    for row in rows:
        assert len(row) == n and set(row) <= set(range(n))
        forward.append([1 << y for y in row])
        back = [0]*n
        for x,y in enumerate(row):
            back[y] |= 1 << x
        backward.append(back)
    return forward, backward


def layer(start, edges, cap=None):
    seen = {start: ''}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        w = seen[x]
        if cap is not None and len(w) >= cap:
            continue
        for i, y in enumerate(edges(x)):
            if y not in seen:
                seen[y] = w + 'ab'[i]
                queue.append(y)
    return seen


def subsets(start, rel, cap=None):
    return layer(start, lambda x: (take(x, a) for a in rel), cap)


def verify(rows, q):
    n = len(rows[0])
    assert len(rows) == 2 and n >= 2
    f,b = relations(rows)
    for rel in [f,b]:
        x = 1 << q
        for _ in range(n):
            x |= take(x, rel[0]) | take(x, rel[1])
        assert x == (1<<n)-1
    sets = subsets((1 << n)-1, f)
    assert any(x.bit_count() == 1 for x in sets)
    best = min((len(w),w) for x,w in sets.items() if not (x >> q) & 1)
    assert len(subsets(1<<q, b)[0]) == best[0]
    return best


def block_path(rows,q,initial,limit,c_num=1,c_den=1):
    """Search ALL short (p,z), and for each reachable image ALL legal prepends.
    A block u is admissible if Ru is contained in R. Compute u^-1(T) and
    u^-1(Q minus R) simultaneously to avoid enumerating transformations.
    Returns None iff there is no legal path at these constants.
    """
    n = len(rows[0])
    full = (1 << n)-1
    f,b = relations(rows)
    pp = subsets(full, f, initial)
    zz = subsets(1 << q,b,initial)
    for r,p in pp.items():
        suffix = {s&r:w[::-1] for s,w in zz.items()}
        for k in range(n,0,-1):
            for t in list(suffix):
                if t.bit_count() != k:
                    continue
                req = (k*k*c_num + n*c_den - 1)//(n*c_den)
                ends = layer((t,full^r),lambda pair: (
                    (take(pair[0],a),take(pair[1],a)) for a in b), limit)
                for (s,bad), rev in ends.items():
                    if bad&r or (s&r).bit_count() > k-req:
                        continue
                    suffix.setdefault(s&r,rev[::-1]+suffix[t])
        if 0 in suffix:
            w = p+suffix[0]
            x = full
            for i in w:
                x = take(x,f['ab'.index(i)])
            assert not x&(1<<q)
            return w
    return None


def compare(rows,q,r,t,cap):
    """Best remaining predecessor count among blocks that return to R."""
    n = len(rows[0])
    f,b = relations(rows)
    assert t and t&r == t
    outside = ((1<<n)-1)^r
    ends = layer((t,outside),lambda pair: (
        (take(pair[0],a),take(pair[1],a)) for a in b),cap)
    return min(((s&r).bit_count(),len(w),w[::-1]) for (s,bad),w in ends.items()
               if not bad&r)


def hunt(n):
    full = (1<<n)-1
    tables = list(product(range(n),repeat=n))
    for i,a in enumerate(tables):
        for b in tables[:i]:
            rows = a,b
            f,inv = relations(rows)
            if set(a+b) != set(range(n)):
                continue
            start = subsets(full,f,n)
            tests = subsets(1,inv,n)
            for r,p in start.items():
                if r == full or r.bit_count()<3:
                    continue
                for s,rev in tests.items():
                    t = s&r
                    if not 1<t.bit_count()<r.bit_count():
                        continue
                    if min((s&y).bit_count() for y in subsets(r,f,n)):
                        continue
                    local = compare(rows,0,r,t,n)
                    if local[0]<t.bit_count():
                        continue
                    try:
                        best = verify(rows,0)
                    except (AssertionError,ValueError,KeyError):
                        continue
                    print(rows, 'p,z', p,rev[::-1], 'R,T',list(bits(r)),list(bits(t)),
                        'local',local,'global',best,'chosen',block_path(rows,0,n,n),flush=True)
                    return
    print('none',n,flush=True)



def cases():
    """Replay the fixed witnesses. Check small prepend bounds by literal words."""
    rows = (1,0,0,2), (0,3,1,2)
    assert verify(rows,0) == (4,'aaba')
    r,t = 13,9
    assert compare(rows,0,r,t,4)[0] == 2
    assert compare(rows,0,r,t,5)[0] == 1
    assert compare(rows,0,r,t,8)[0] == 0
    print('4 states: return minima for caps 4,5,8 = 2,1,0')
    rows = (1,0,3,2,0,5,5), (0,2,1,4,5,6,3)
    f,b = relations(rows)
    length,w = verify(rows,0)
    assert (length,w) == (12,'abaabbbabbba')
    full = 127
    assert block_path(rows,0,1,7) is None
    assert block_path(rows,0,1,8) == w
    assert block_path(rows,0,2,5) == w
    assert compare(rows,0,full,18,7)[0]==1
    tests = subsets(1,b)
    assert min(len(z) for x,z in tests.items() if not x&1 and x.bit_count() < 2) == 9
    # Independent forward evaluation of strings, with multiplicity.
    def trace(s,u):
        for letter in u:
            s = rows['ab'.index(letter)][s]
        return s
    words = [''.join(w) for j in range(8) for w in product('ab', repeat=j)]
    tight = [tuple(i for i in range(7) if trace(i,u+'a')==0) for u in words]
    assert {x for x in tight if len(x)<2} == {(0,)}
    assert {trace(i,'abaabbbabbbaabbababbabaabbba') for i in range(7)}=={0}
    # Test each permitted initial image and suffix, then expand only strict
    # descents. Checking mere strict descent also rules out every c>0.
    for p,z in product(['','a','b'],repeat=2):
        R = {trace(i,p) for i in range(7)}
        T = frozenset(i for i in R if trace(i,z)==0)
        queue = [T]
        for S in queue:
            assert S
            for v in words:
                if not {trace(i,v) for i in R}<=R:
                    continue
                U = frozenset(i for i in R if trace(i,v) in S)
                if len(U)<len(S) and U not in queue:
                    queue.append(U)
    T = 1
    sizes=[]
    for c in w[::-1]:
        T = take(T,b['ab'.index(c)])
        if c=='a':
            sizes.append(T.bit_count())
    assert sizes==[2,3,1,1,0]
    print('7 states: optimum',length,w,'reverse sizes after a',sizes)
    print('7 states: no strict path at (1,7), paths at (1,8) and (2,5)')
    rows = (4,1,5,5,5,0,1,0), (0,2,3,1,5,6,7,4)
    assert verify(rows,0)==(9,'abbbbabaa')
    f,b = relations(rows)
    candidates = subsets(1,b,8)
    assert min(x.bit_count() for x in candidates if not x&1)==2
    v='abbbbaa'
    def output(x):
        for c in v:
            x = rows['ab'.index(c)][x]
        return x
    assert [output(x) for x in range(8)]==[0,0,4,4,4,5,0,5]
    R=b[0][0]
    assert R==160
    costs = []
    for _ in range(12):
        s = R
        for c in v[::-1]:
            s = take(s,b['ab'.index(c)])
        costs.append((s&~1).bit_count()+2*(s&1))
        R = take(R,b[1])
    assert costs==[2,3]*6
    print('8 states: gate',v,'rotation scores',costs)
    print('8 states: a strict flux inequality does not force descent with two outside cycles')


if __name__ == '__main__':
    import sys
    if len(sys.argv) == 1:
        cases()
    for arg in sys.argv[1:]:
        hunt(int(arg))
