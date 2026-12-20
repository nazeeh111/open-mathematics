"""Supplementary switching and partition tests on six small graphs."""
from itertools import combinations
from functools import lru_cache

if not __debug__:
    raise ValueError("Run with assertion checks enabled")


def complete(a, b):
    return [(u, v) for u in a for v in b]


def block(start, kind):
    if kind == 7:
        return complete(range(start, start + 3), range(start + 3, start + 7)), list(range(start + 3, start + 7))
    a, b = range(start, start + 4), range(start + 4, start + 8)
    defects = [(start, start + 4), (start, start + 5)]
    return [e for e in complete(a, b) if e not in defects], [start, start, start + 4, start + 5]


def cuts(a, b):
    left, ports = block(0, a)
    right, others = block(a, b)
    if a == 8 and b == 8:
        others[1], others[2] = others[2], others[1]
    return left + right + list(zip(ports, others))


def five_visits():
    # 0..5 form K33; 6 is isolated within the same smoothed component.
    # Each of 7..11 smooths one pair into that component and one into 12..15.
    left = complete(range(3),range(3,6))
    first = [(0,1),(2,6),(3,6),(4,6),(5,6)]
    second = [(12,14),(12,14),(12,15),(13,15),(13,15)]
    return (left + [(7+i,v) for i,pair in enumerate(first) for v in pair]
            + [(7+i,v) for i,pair in enumerate(second) for v in pair]
            + [(12,13),(13,14),(14,15)])


def cycle_codes(edges):
    n = len(edges) // 2
    assert len(set(tuple(sorted(e)) for e in edges)) == 2*n
    adj = [set() for _ in range(n)]
    for v,w in edges:
        assert v != w
        adj[v].add(w)
        adj[w].add(v)
    assert all(len(t)==4 for t in adj)
    assert all(not adj[v] & adj[w] for v,w in edges)
    for deleted in combinations(range(n),2):
        unseen = set(range(n)) - set(deleted)
        queue = [unseen.pop()]
        for v in queue:
            for w in adj[v] & unseen:
                unseen.remove(w)
                queue.append(w)
        assert not unseen
    # Track each edge as a linear functional on fundamental-cycle coordinates.
    queue, p = [0],{0:None}
    for v in queue:
        for w in adj[v]:
            if w not in p:
                queue.append(w)
                p[w] = v
    indices = {frozenset(e):i for i,e in enumerate(edges)}
    tree = {indices[frozenset((v,p[v]))] for v in queue[1:]}
    codes = [0]*(2*n)
    for k,i in enumerate(sorted(set(range(2*n))-tree)):
        codes[i] = 1<<k
        for v in edges[i]:
            while p[v] is not None:
                codes[indices[frozenset((v,p[v]))]] ^= 1<<k
                v = p[v]
    assert k==n and all(c.bit_count() % 2 for c in codes)
    return codes


def cover(edges,codes):
    n = len(edges)//2
    # Complementary assignments y and y+1_all represent the same partition.
    # For any partition F(y), balanced weight classes modulo cuts are the
    # span of the projected stars at vertices, each restricted to F(y).
    rem = (1 << (1<<n)) - 1
    # Bit h in var[i] records bit i of weight class h.
    var = [(rem//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    for y in range(1<<n):
        rows = [0]*n
        for (v,w), c in zip(edges,codes):
            if (y&c).bit_count() % 2:
                rows[v] ^= c
                rows[w] ^= c
        basis = {}
        for row in rows:
            assert not row.bit_count() % 2
            row &= (1<<n)-1
            while row:
                k = row.bit_length()
                if k not in basis:
                    basis[k] = row
                    break
                row ^= basis[k]
        # Simultaneously eliminate all weight classes against this basis.
        residual = var.copy()
        outside = 0
        for i in reversed(range(n)):
            if i+1 not in basis:
                outside |= residual[i]
            else:
                b = basis[i+1] ^ (1<<i)
                while b:
                    j = (b & -b).bit_length()-1
                    residual[j] ^= residual[i]
                    b ^= 1 << j
        rem &= outside
        if not rem:
            break
    return {h for h in range(1<<n) if rem>>h&1}, y+1


def sigma(edges,xi):
    n = len(edges)//2
    universe = (1<<n)-1
    weighted = {}
    for mask in range(1,universe):
        if not 4 <= mask.bit_count() <= n-2:
            continue
        inside = [[] for _ in range(n)]
        out = {}
        b = 0
        for e,(v,w) in enumerate(edges):
            if not mask>>v & 1:
                v,w = w,v
            if not mask>>v & 1:
                continue
            if mask>>w & 1:
                inside[v].append((w,e in xi))
                inside[w].append((v,e in xi))
            else:
                out.setdefault(w,[]).append((v,e in xi))
                b += 1
        if b > 10:
            continue
        queue = [(mask & -mask).bit_length()-1]
        switch = {queue[0]:0}
        good = True
        for v in queue:
            for w,s in inside[v]:
                if w not in switch:
                    switch[w] = switch[v] ^ s
                    queue.append(w)
                if switch[w] != switch[v]^s:
                    good = False
        if len(queue) < mask.bit_count():
            continue
        value = 2 if b==4 else int(b==6 and mask.bit_count()<=n-4 and len(out)==3 and all(len(a)==2 for a in out.values()))
        if good:
            j = 0
            for ends in out.values():
                t = sum(switch[v]^s for v,s in ends)
                j += min(t,len(ends)-t)
            value = max(value,6-b+j)
        if value:
            weighted[mask] = value
    @lru_cache(None)
    def best(mask):
        if mask.bit_count()<4:
            return 0
        v = mask & -mask
        result = best(mask^v)
        for z,x in weighted.items():
            if z & v and z & mask == z:
                result = max(result, x+best(mask^z))
        return result
    return best(universe),weighted


def main():
    for name,edges in [('K44',complete(range(4),range(4,8))),
                       ('C11(1,3)',[(i,(i+d)%11) for i in range(11) for d in (1,3)]),
                       ('7+7',cuts(7,7)),('7+8',cuts(7,8)),('8+8',cuts(8,8)),('five_visits',five_visits())]:
        n = len(edges)//2
        codes = cycle_codes(edges)
        one = 0
        for c in codes:
            one ^= c
        one &= (1<<n)-1
        rem,tried = cover(edges,codes)
        print(name, 'n', n, 'classes',1<<n,'partitions tried',tried,'uncovered',len(rem),'all-one absent',one in rem, flush=True)
        assert not rem
        if name == 'five_visits':
            for marked in (set(), {9,12}):
                value,weighted = sigma(edges,marked)
                payment = weighted.get((1<<6)-1,0)
                print('  changed',sorted(marked),'D weight',payment,'sigma',value,flush=True)
                assert payment == value == int(bool(marked))
        if '+' in name:
            cut, _ = map(int,name.split('+'))
            for marked in (set(), {2*n-4, 2*n-1}):
                value,weighted = sigma(edges,marked)
                mask = (1<<cut)-1
                other = ((1<<n)-1)^mask
                diff = 0
                for e in marked:
                    diff ^= codes[e]
                expected = 4 if not marked else {'7+7':4, '7+8':5, '8+8':6}[name]
                assert value == expected and (not marked or diff)
                print('  changed',sorted(marked),'xi nonzero',bool(diff),'weights on halves',weighted[mask],weighted[other],'sigma',value,flush=True)

if __name__ == '__main__':
    main()
