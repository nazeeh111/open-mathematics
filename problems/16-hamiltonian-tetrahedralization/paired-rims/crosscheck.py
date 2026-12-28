"""Additional tests on actual triangle lists. Does not use five-contact states."""
from collections import defaultdict
from functools import cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O.")


@cache
def caps(i, k):
    """All triangulations on the sites i through k, rooted at side ik."""
    if k == i+1:
        return ((),)
    return tuple(p + q + ((i, j, k),) for j in range(i+1, k)
                 for p in caps(i, j) for q in caps(j, k))


def sphere(cap, word):
    m, n = word.count("A"), word.count("B")
    assert len(cap) == m-2
    faces = list(cap) + [(m, m+j, m+j+1) for j in range(1, n-1)]
    a = b = 0
    for ch in word:
        if ch == "A":
            faces.append((a, (a+1) % m, m+b))
            a = (a+1) % m
        else:
            assert ch == "B"
            faces.append((a, m+b, m+(b+1) % n))
            b = (b+1) % n
    assert a == b == 0
    return faces


def dual(faces):
    incidence = {}
    adj = [set() for f in faces]
    for i, face in enumerate(faces):
        for side in combinations(sorted(face), 2):
            incidence.setdefault(side, []).append(i)
    for i, j in incidence.values():
        adj[i].add(j)
        adj[j].add(i)
    assert all(len(a) == 3 for a in adj)
    return adj


def count_cycles(adj, m, n, required=()):
    """Count cycles in the actual graph by introducing one node at a time.
    The selected edges crossing from seen to unseen nodes are paired by paths
    on the seen side. An entry of the dictionary counts such path systems.
    """
    fan_begin, ring_begin = m-2, m+n-4
    order, seen = [], set()
    for u in range(ring_begin, len(adj)):
        order.append(u)
        seen.add(u)
        for w in adj[u]:
            if fan_begin <= w < ring_begin and w not in seen:
                order.append(w)
                seen.add(w)
        # Introduce a cap node when two of its neighbors have appeared.
        while True:
            v = next((v for v in range(fan_begin)
                      if v not in seen and len(adj[v] & seen) >= 2), None)
            if v is None:
                break
            order.append(v)
            seen.add(v)
    assert sorted(order) == list(range(len(adj)))
    rank = {u:i for i,u in enumerate(order)}
    required = {(u, v) if rank[u] < rank[v] else (v, u) for u, v in required}
    assert all(v in adj[u] for u, v in required)
    counts = {(): 1}
    for i, u in enumerate(order):
        past = {(v, u) for v in adj[u] if rank[v] < i}
        future = [(u, v) for v in adj[u] if rank[v] > i]
        needed = required.intersection(future)
        nxt = defaultdict(int)
        for pairs, count in counts.items():
            rest, ends, closed = [], [], False
            for a, b in pairs:
                if a in past and b in past:
                    closed = True
                elif a in past:
                    ends.append(b)
                elif b in past:
                    ends.append(a)
                else:
                    rest.append((a,b))
            if closed:
                if i == len(adj)-1 and len(pairs) == 1:
                    nxt[()] += count
            elif len(ends) <= 2:
                for add in combinations(future, 2-len(ends)):
                    if not needed.issubset(add):
                        continue
                    path = tuple(sorted(tuple(ends)+add))
                    nxt[tuple(sorted(rest+[path]))] += count
        counts = nxt
    return counts.get((), 0)


def cycles(adj):
    """In a cubic graph the omitted edges form a perfect matching."""
    avoid = [-1]*len(adj)

    def visit():
        choices = []
        for v, nbr in enumerate(adj):
            if avoid[v] < 0:
                options = sorted(u for u in nbr if avoid[u] < 0)
                choices.append((len(options), v, options))
        if not choices:
            seq = [0]
            prev = avoid[0]
            while True:
                i = seq[-1]
                j = min(adj[i]-{prev, avoid[i]})
                if j == 0:
                    if len(seq) == len(adj):
                        yield tuple(seq)
                    return
                seq.append(j)
                prev = i
        else:
            _, v, options = min(choices)
            for u in options:
                avoid[v], avoid[u] = u, v
                yield from visit()
                avoid[v] = avoid[u] = -1

    yield from visit()


def edges(order):
    return {frozenset((u, v)) for u, v in zip(order, order[1:]+order[:1])}


def check_turns(faces):
    g = dual(faces)
    # A cycle omitting an edge gives the corresponding turn at both its ends.
    required = {frozenset((u, v)) for u, nbr in enumerate(g) for v in nbr}
    small = {x for x in set().union(*faces) if sum(x in t for t in faces) <= 4}
    for order in cycles(g):
        used = edges(order)
        required &= used
        for x in list(small):
            star = {i for i, f in enumerate(faces) if x in f}
            if sum(e <= star for e in used) == len(star)-1:
                small.remove(x)
        if not required and not small:
            return
    raise AssertionError((faces, required, small))


def small_cases():
    regular = odd = 0
    for m in range(3, 8):
        for cap in caps(0, m-1):
            check_turns(sphere(cap, "BA"*m))
            regular += 1
            if m > 4:
                continue
            for gaps in product((1, 3), repeat=m-2):
                body = "A" + "".join("B"*h+"A" for h in gaps)
                for left, right, last in product((1, 2), (1, 2), (0, 1, 3)):
                    tail = "B"*right+"A" if last == 0 else "B"*last+"A"+"B"*right
                    word = "B"*left + body + tail
                    if word != "BA"*m:
                        check_turns(sphere(cap, word))
                        odd += 1
    print("Direct turn and short-star tests:", regular, "alternating and", odd, "other fans")


def marked_examples():
    cap = ((0, 1, 2), (0, 2, 3), (3, 4, 6), (4, 5, 6), (0, 3, 6))
    faces = sphere(cap, "BA"*7)
    g = dual(faces)
    first, second = frozenset((11, 12)), frozenset((20, 21))
    ways = [edges(order) for order in cycles(g)]
    drawn = (0,1,4,2,3,21,22,23,10,11,12,5,6,7,8,9,20,19,18,17,16,15,14,13)
    assert count_cycles(g, 7, 7) == len(ways) == 20 and edges(drawn) in ways
    assert any(first in w for w in ways) and any(second in w for w in ways)
    assert not any(first in w and second in w for w in ways)
    print("Heptagons:", len(ways), "cycles, none containing both specified edges")
    # D = R(R(L(T))) on five leaves. The only doubled gap is the second.
    cap = ((1, 2, 3), (0, 1, 3), (0, 3, 4), (0, 4, 5))
    faces = sphere(cap, "BABABBABABABA")
    g = dual(faces)
    assert g[9] == {4, 10, 21}  # F touches C_1, A_0 and Z
    ways = [edges(order) for order in cycles(g)]
    assert count_cycles(g, 6, 7) == len(ways) == 14
    assert all(frozenset((9, 21)) in w for w in ways)
    print("One even gap with s = 2:", len(ways), "cycles, each using FZ")
    faces = sphere(((1, 2, 3), (0, 1, 3)), "BABABBABAB")
    g = dual(faces)
    assert g[6] == {2, 7, 15}
    ways = [edges(order) for order in cycles(g)]
    assert count_cycles(g, 4, 6) == len(ways) == 6
    assert all(frozenset((6, 15)) in w for w in ways)
    print("One even gap with s = 1:", len(ways), "cycles, each using FE")


def det(points, f, p):
    """Signed sixfold volume of the cone from p to f."""
    (a,b,c), (d,e,h), (x,y,z) = [
        tuple(u-v for u,v in zip(points[i], p)) for i in f]
    return a*(e*z-h*y)-b*(d*z-h*x)+c*(d*y-e*x)


def geometry():
    # Scaled by 5 to make p integral.
    v = [(5,5,50), (-5,5,50), (-5,-5,50), (5,-5,50),
         (10,0,-55), (0,10,-50), (-10,0,-55), (0,-10,-50)]
    p = (0,8,0)
    faces = sphere(((0,1,2), (0,2,3)), "BA"*4)
    D = faces.index((0,1,5))
    supports = set()
    for f in combinations(range(8), 3):
        values = [det(v, f, a) for a in v]
        if min(values) == 0 or max(values) == 0:
            supports.add(frozenset(i for i, x in enumerate(values) if x == 0))
    assert supports == {frozenset(range(4))} | set(map(frozenset, faces[2:]))
    volume = 0
    for i, f in enumerate(faces):
        at_zero = det(v, f, (0,0,0))
        assert at_zero and all(at_zero * det(v, f, a) >= 0 for a in v)
        sign = at_zero * det(v, f, p)
        assert sign < 0 if i == D else sign > 0
        volume += abs(at_zero)
    g = dual(faces)
    tours = list(cycles(g))

    def check(skip, apex, volume, contact=None):
        for order in tours:
            for i, u in enumerate(order):
                if u not in skip and order[i-1] in skip:
                    path = (order[i:]+order[:i])[:len(order)-len(skip)]
                    if set(path) & skip:
                        continue
                    if contact and {path[0], path[-1]} != contact:
                        continue
                    cells = [faces[j] for j in path]
                    assert all(len(set(a) & set(b)) == 2 for a,b in zip(cells, cells[1:]))
                    vols = [abs(det(v, f, apex)) for f in cells]
                    assert min(vols) > 0 and sum(vols) == volume
                    return
        raise AssertionError((skip, apex, contact))

    check({i for i, f in enumerate(faces) if 5 in f}, v[5], volume)
    for pair in combinations(g[D], 2):
        check({D}, p, volume + abs(det(v, faces[D], p)), set(pair))
    assert volume == 828*125 and volume + abs(det(v, faces[D], p)) == 832*125
    print("One square facet: pull and all three pairs, sixfold volumes 828 and 832")


if __name__ == "__main__":
    marked_examples()
    geometry()
    small_cases()
