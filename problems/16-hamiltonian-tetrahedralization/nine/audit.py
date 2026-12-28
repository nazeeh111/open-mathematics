"""Independent finite proof and tests on explicit disks. Run python3 audit.py."""
from itertools import combinations, product
from collections import defaultdict


def verify(ok, what):
    if not ok:
        raise RuntimeError(what)


def pairs(A):
    if not A:
        yield ()
        return
    for i in range(1, len(A), 2):
        for left in pairs(A[1:i]):
            for right in pairs(A[i+1:]):
                yield ((A[0], A[i]),)+left+right


def canon(edges):
    return tuple(sorted(tuple(sorted(e)) for e in edges))


def adjacent(p, n=9):
    i, j = p
    return ((j-i) % n) in (1, n-1)


def trace(edges):
    """Read the end pairing of glued paths, rejecting closed components."""
    graph = defaultdict(list)
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    verify(all(1 <= len(a) <= 2 for a in graph.values()), "branch")
    ends = {u for u in graph if len(graph[u]) == 1}
    result, seen = [], set()
    while ends:
        u = ends.pop()
        v, prev = u, None
        seen.add(u)
        while True:
            prev, v = v, next(x for x in graph[v] if x != prev)
            seen.add(v)
            if v in ends:
                break
        ends.remove(v)
        result.append((u, v))
    return canon(result) if len(seen) == len(graph) else None


def reachable():
    ring = range(9)
    states = [p for A in combinations(ring, 6) for p in pairs(A)]
    consecutive = {p for p in states if all(map(adjacent, p))}
    blocks = [{i, (i+1) % 9, (i+2) % 9} for i in ring]
    goal = {p for p in consecutive if set(ring)-set(sum(p, ())) not in blocks}
    verify((len(states), len(consecutive), len(goal)) == (420, 30, 21), "state count")
    # Build local transfers by gluing the two matchings along common
    # terminals, rejecting a component with no external ends.
    pred = [defaultdict(set) for _ in ring]
    for i, q in product(ring, states):
        inner = set(sum(q, ()))
        a, b = (i-1) % 9, i
        J = [j for j in [a, b] if j in inner]
        if not J:
            continue
        for L in combinations([a, b], len(J)):
            for P in pairs(tuple(J)+tuple(9+v for v in reversed(L))):
                output = trace(q+P)
                if output is not None:
                    out = canon((u % 9, v % 9) for u, v in output)
                    pred[i][out].add(q)
    # Search modulo rotations and reflections, then verify without
    # taking any quotient.
    flags = [dict(zip(ring, ((d*i+t) % 9 for i in ring)))
             for d in (-1, 1) for t in ring]
    perms = [{q:canon([(f[u], f[v]) for u, v in q]) for q in states}
             for f in flags]
    bit = {q:1 << i for i, q in enumerate(states)}
    def symmetries(S):
        return {sum(bit[f[q]] for q in S) for f in perms}
    def decode(B):
        return [q for q in states if B & bit[q]]
    def contained(X, Y):
        return (X | Y) == Y
    current = symmetries(goal)
    while True:
        extra = set()
        seen = set()
        for x in current:
            if x in seen:
                continue
            S = decode(x)
            seen.update(symmetries(S))
            for table in pred:
                A = set().union(*(table[q] for q in S))
                B = sum(bit[q] for q in A)
                if not any(contained(y, B) for y in current):
                    extra.update(symmetries(A))
        if not extra:
            break
        smaller = []
        for x in sorted(current | extra, key=int.bit_count):
            if not any(contained(y, x) for y in smaller):
                smaller.append(x)
        current = set(smaller)
    verify(len(current) == 2008, "reverse closure")
    # Verify every labelled preimage, including nonrepresentatives.
    verify(any(contained(S, sum(bit[q] for q in goal)) for S in current), "start")
    for X in current:
        states_in_X = decode(X)
        for table in pred:
            inverse = set().union(*(table[q] for q in states_in_X))
            mask = sum(bit[q] for q in inverse)
            verify(any(contained(S, mask) for S in current), "preimage")
    print("Reverse closure", len(current), "sets,", 9*len(current), "preimages")
    return bit, current


RING = tuple(range(9))
FOURS = list(combinations(RING, 4))


def certified():
    ans = defaultdict(set)
    count = 0
    for A in combinations(RING, 6):
        groups = []
        for i in RING:
            if i not in A:
                j = (i+1) % 9
                group = [j]
                while j in A:
                    j = (j+1) % 9
                    group.append(j)
                groups.append(group)
        for phase in (0, 1):
            shaded = A[phase:] + A[:phase]
            Q = canon(zip(shaded[::2], shaded[1::2]))
            blue = [z for z in RING if sum(i < z for i in A) % 2 == phase]
            for U in combinations(blue, 2):
                for g, h in combinations(groups, 2):
                    sign = {}
                    found = set()
                    valid = True
                    for x, y in product(g, h):
                        R = {x, y}
                        endpoints = tuple(sorted(R.symmetric_difference(U)))
                        for matching in pairs(endpoints):
                            if any((u in R) == (v in R) for u, v in matching):
                                continue
                            P = 0
                            for u, v in matching:
                                a, b = (u, v) if u in R else (v, u)
                                j, L, step = 0, 1, (b+1) % 9
                                while step != a:
                                    j += step in R
                                    L += 1
                                    step = (step+1) % 9
                                P += L-3*(j+1)
                            # Normalize the sign by a common power of i.
                            s = (-1)**(g.index(x)+h.index(y)) * (1j)**(-P % 4)
                            if s != sign.setdefault(P % 2, s):
                                valid = False
                            if len(endpoints) == 4:
                                found.add(matching)
                    if valid and found:
                        count += 1
                        for k in found:
                            ans[k].add(Q)
    verify(count == 567, "prescription count")
    print("Signed prescriptions", count)
    return ans


def hex_states(E):
    """Build covers of a hexagon from the middle polygon and its ends."""
    def left(i):
        return (i-1) % 6

    if not E:
        for x, y in combinations(range(6), 2):
            if not adjacent((x, y), 6):
                yield from pairs(tuple(i for i in range(6) if i not in (x, y)))
        return
    free = set(range(6)) - set(E) - set(map(left, E))
    for closed in (None, *E):
        # A closed ear contributes both contacts. The others contribute
        # one each, passed on to white sides of the middle polygon.
        double = () if closed is None else ((left(closed), closed),)
        singles = [i for i in E if i != closed]
        for white in product(*[(i, left(i)) for i in singles]):
            positive = 4 - len(white) - 2*len(double)
            for black in combinations(sorted(free), positive):
                if len(E) == 1 and double:
                    order = tuple((closed+i) % 6 for i in range(1, 5))
                    positions = {order.index(v) for v in black}
                    if positions not in ({0, 2}, {1, 2}, {1, 3}):
                        continue
                # For a quadrilateral the counts are 2+2 or 1+1. In
                # the triangular case we have two white contacts.
                for p in pairs(tuple(sorted(white+black))):
                    yield canon(p+double)


def core_checks(bit, family, signed):
    """Replay every core case independently of the JavaScript program."""
    count = 0

    def pack(options):
        return sum(bit[q] for q in set(options))

    def test(name, choices, ordinary=None):
        nonlocal count
        requests = [tuple(pack(C) for C in outcomes) for outcomes in choices]
        extra = 0
        for S in family:
            first = next((j for j, R in enumerate(requests)
                          if R and all(C & S for C in R)), None)
            verify(first is not None, name)
            if ordinary is not None and first >= ordinary:
                extra += 1
        if ordinary is not None:
            verify(extra == 8, "one-ear rotations")
            print("Additional sets covered by the two one-ear rotations", extra)
        count += len(family)

    def combine(A, B, p):
        # Use a fresh vertex 9 at the cut. Both smaller matchings end
        # there. Follow each resulting path from its first exposed end.
        def label_a(i):
            return 9 if i == p else i

        def label_b(i):
            return 9 if i == 5 else 4+i

        edges = [(label_a(x), label_a(y)) for x, y in A]
        edges += [(label_b(x), label_b(y)) for x, y in B]
        return trace(edges)

    def active(Q):
        return set(sum(Q, ()))

    H = {}
    for size in range(4):
        for E in combinations(range(6), size):
            if not any(adjacent(p, 6) for p in combinations(E, 2)):
                H[E] = tuple(hex_states(E))
    verify(len(H) == 18, "hexagon list")
    for EA, A in H.items():
        if 5 not in EA:
            continue
        for EB, B in H.items():
            options = set()
            for a, b in product(A, B):
                cuts = active(a) & {4, 5}
                if 5 in active(b) and len(cuts) == 1:
                    options.add(combine(a, b, next(iter(cuts))))
                if 5 not in active(b) and (4, 5) in a:
                    options.add(combine(tuple(p for p in a if 4 not in p), b, None))
            test(("chord", EA, EB), [[options]])
    for EB, B in H.items():
        if 0 in EB or 5 in EB:
            continue
        for EA, A in H.items():
            responses = []
            for b in B:
                if 5 in active(b):
                    responses.append([
                        {combine(a, b, p) for a in A if active(a) & {4, 5} == {p}}
                        for p in (4, 5)])
            test(("interior cut", EA, EB), responses)
        if EB == (1, 4):
            continue
        responses = []
        for b in B:
            if 5 in active(b):
                # Pass the end through either of two ears, closing the other.
                responses.append([
                    {combine((other, (x, 4)), b, 4) for x in ear}
                    for ear, other in [((0, 1), (2, 3)), ((2, 3), (0, 1))]])
                continue
            possible = []
            for x, y in b:
                # Both ends of the other pair must lie on the same side
                # of x in the linear order for xy to be outermost.
                (u, v), = (pair for pair in b if x not in pair)
                if u < x < v:
                    continue
                possible.append({canon([(4+u, 4+v), (i, 4+y), (j, 4+x)])
                                 for i, j in product((0, 1), (2, 3))})
            responses.append(possible)
        test(("meeting chords", EB), responses)

    def rotation(i):
        def state(a):
            return canon([((i+k) % 9, (i+k+1) % 9) for k in (a, 4, 6)])
        return [{state(0)}, {state(1)}]

    def allowed(E, T):
        if set(E) & set(T):
            return False
        if any(not {(i-1) % 9, (i+1) % 9} & set(T) for i in E):
            return False
        for a in RING:
            for r, bound in enumerate((1, 2, 3, 3), 3):
                if a not in E and (a+r) % 9 not in E:
                    if sum((a+j) % 9 in T for j in range(1, r)) > bound:
                        return False
        return True

    test("no ears", [rotation(i) for i in RING])
    for E, total in [((0,), 17), ((0, 3), 17), ((0, 4), 21), ((0, 3, 6), 12)]:
        requests = []
        for T in FOURS:
            if allowed(E, T):
                requests.append([{q for q in signed[p] if all(
                    active(q) & {(i-1) % 9, i} for i in E)} for p in pairs(T)])
        verify(len(requests) == total, ("marks", E))
        if E == (0,):
            requests.extend(rotation(i) for i in RING if (-i) % 9 in (5, 7))
        test(("ears", E), requests, total if E == (0,) else None)
    verify(count == 493968, "core count")
    print("Core checks", count)


def octagon():
    """A balanced example where all odd sites have just one common neighbor."""
    F = [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 0), (0, 2, 4), (0, 4, 6)]
    j = 0
    for i, n in enumerate((1, 1, 1, 2, 1, 1, 1, 0)):
        k = (i+1) % 8
        F.append((i, k, 8+j))
        for _ in range(n):
            F.append((k, 8+j, 8+(j+1) % 8))
            j = (j+1) % 8
    sides = [tuple(sorted((8+i, 8+(i+1) % 8))) for i in range(8)]
    owner = defaultdict(list)
    for i, face in enumerate(F):
        for edge in combinations(sorted(face), 2):
            owner[edge].append(i)
    verify({e for e in owner if len(owner[e]) == 1} == set(sides), "octagon boundary")
    color = {owner[sides[0]][0]: 0}
    for _ in F:
        for L in owner.values():
            if len(L) == 2:
                a, b = L
                for t, u in ((a, b), (b, a)):
                    if t in color:
                        verify(color.setdefault(u, 1-color[t]) != color[t], "coloring")
    verify(len(color) == len(F), "octagon connected")
    verify([color[owner[e][0]] for e in sides] == [0]*4+[1]*4, "balanced octagon")
    sphere = F+[(a, b, 16) for a, b in sides]
    nbr = [{z for f in sphere if i in f for z in f if z != i} for i in range(17)]
    verify(list(map(len, nbr)) == [6, 4, 6, 4, 8, 4, 6, 4, 6, 5, 5, 5, 4, 5, 5, 5, 8],
           "balanced degree sequence")
    odd = {i for i, others in enumerate(nbr) if len(others) % 2}
    verify(odd == {9, 10, 11, 13, 14, 15}, "balanced odd sites")
    verify([i for i, L in enumerate(nbr) if odd <= L | {i}] == [16], "unique site")
    print("Balanced octagon: six odd neighbors, enlarged rim length 12")


def polygons(i, j):
    if j == i+1:
        yield ()
    for k in range(i+1, j):
        if len({i % 3, j % 3, k % 3}) != 3:
            continue
        for left in polygons(i, k):
            for right in polygons(k, j):
                yield left+right+((i, k, j),)


def disks():
    for P in polygons(0, 8):
        yield P, list(RING)
        for E in [(), (0,), (0, 3), (0, 4), (0, 3, 6)]:
            F = list(P)
            for i in RING:
                j = (i+1) % 9
                F.extend(((i, j, i+9), (i+9, j+9, j)))
            boundary = [i+9 for i in RING]
            for v, i in enumerate(E, 18):
                a, b = boundary[i-1], boundary[(i+1) % 9]
                F.extend(((a, i+9, b), (a, v, b)))
                boundary[i] = v
            yield F, boundary


def analyze(F, rim, predicted):
    # The full graph has one external leaf per rim side.
    node = lambda i: len(F)+i
    owner = defaultdict(list)
    for t, face in enumerate(F):
        for e in combinations(sorted(face), 2):
            owner[e].append(t)
    for j, u in enumerate(rim):
        owner[tuple(sorted((u, rim[(j+1) % 9])))].append(node(j))
    verify(all(len(L) == 2 for L in owner.values()), "side incidence")
    graph = defaultdict(list)
    for a, b in owner.values():
        graph[a].append(b)
        graph[b].append(a)
    black = {graph[node(i)][0] for i in RING}
    white = set()
    while len(black)+len(white) < len(F):
        old = len(black)+len(white)
        white = {j for i in black for j in graph[i] if j < len(F)}
        black.update(j for i in white for j in graph[i])
        verify(not (black & white), "bipartite")
        verify(len(black)+len(white) > old, "disconnected weak dual")
    inside = {i for i in black if all(j < len(F) for j in graph[i])}
    # Each white triangle omits an interior side, paired with a distinct
    # black triangle. Each remaining black triangle omits a boundary side.
    available = set()
    W = sorted(white)
    def matches(selections):
        k = len(selections)
        if k != len(W):
            for b in graph[W[k]]:
                if b not in selections:
                    selections[b] = W[k]
                    matches(selections)
                    del selections[b]
            return
        if not inside <= selections.keys():
            return
        bleft = sorted(black-selections.keys())
        for ports in product(*([j for j in graph[b] if j >= len(F)] for b in bleft)):
            cuts = list(selections.items())+list(zip(bleft, ports))
            links = {u:[v for v in L if (u, v) not in cuts and (v, u) not in cuts]
                     for u, L in graph.items()}
            seen, Q = set(), []
            for j in RING:
                if node(j) in seen or node(j) in ports:
                    continue
                prev, u = -1, node(j)
                seen.add(u)
                while True:
                    prev, u = u, next(v for v in links[u] if v != prev)
                    seen.add(u)
                    if u >= len(F):
                        break
                Q.append((j, u-len(F)))
            if len(seen) == len(F)+6:
                available.add(canon(Q))
    matches({})
    # Now enumerate incidence paths independently. At an interior site,
    # the last white triangle incident to it must complete its degree.
    degree = {v:(1 if v in rim else 2) for face in F for v in face}
    factors = defaultdict(list)
    for face in W:
        for a, b in combinations(F[face], 2):
            factors[face].append((a, b))
    W.sort(key=lambda w: -len(set(F[w]) & set(rim)))
    I = set(degree)-set(rim)
    last = {v:k for k, w in enumerate(W) for v in F[w] if v in I}
    finish = [[v for v in F[w] if last.get(v) == k] for k, w in enumerate(W)]
    M = defaultdict(list)
    types = set()
    def walk(k):
        if k != len(W):
            for a, b in factors[W[k]]:
                if len(M[a]) < degree[a] and len(M[b]) < degree[b]:
                    M[a].append(b)
                    M[b].append(a)
                    if all(len(M[v]) == 2 for v in finish[k]):
                        walk(k+1)
                    M[a].pop()
                    M[b].pop()
            return
        if not all(len(M[v]) == 2 for v in I):
            return
        connections = []
        for u in rim:
            if M[u]:
                prev, v = u, M[u][0]
                while v in I:
                    prev, v = v, next(z for z in M[v] if z != prev)
                if u < v:
                    connections.append((rim.index(u), rim.index(v)))
        types.add(canon(connections))
    walk(0)
    verify(types, "no boundary factor")
    claims = sum(len(predicted[t]) for t in types)
    for t in types:
        verify(predicted[t] <= available, ("missing predicted state", t, predicted[t]-available))
    return available, claims


def examples():
    """Verify the cover in Figure 1 and the obstruction to fixed contacts."""
    polygon = [(0, 1, 2), (0, 2, 4), (2, 3, 4), (0, 4, 5),
               (0, 5, 7), (5, 6, 7), (0, 7, 8)]
    target = ((0, 1), (3, 4), (6, 7))
    paths = [(0,), (2, 1, 3), (5, 4, 6)]
    verify(sorted(sum(paths, ())) == list(range(7)), "illustrated partition")
    for path, (x, y) in zip(paths, target):
        verify({x, x+1} <= set(polygon[path[0]]) and
               {y, y+1} <= set(polygon[path[-1]]), "illustrated contacts")
        verify(all(len(set(polygon[i]) & set(polygon[j])) == 2
                   for i, j in zip(path, path[1:])), "illustrated transitions")
    sites = (0, 2, 3, 5, 6, 8)
    wheel = [(9, sites[j-1], v) for j, v in enumerate(sites)]
    wheel.extend((i-1, i, i+1) for i in (1, 4, 7))
    choices, _ = analyze(wheel, list(RING), defaultdict(set))
    verify(target not in choices, "fixed contacts")
    verify(((1, 2), (4, 5), (7, 8)) in choices, "rotated contacts")
    print("Illustrated cover and three-ear example checked")


def main():
    bit, family = reachable()
    predicted = certified()
    core_checks(bit, family, predicted)
    octagon()
    examples()
    cases = covers = claims = 0
    for F, rim in disks():
        A, n = analyze(F, rim, predicted)
        X = sum(bit[q] for q in A)
        verify(all(X & B for B in family), "restoration")
        covers += len(A)
        claims += n
        cases += 1
    verify((cases, covers, claims) == (54, 9525, 5933), "sample totals")
    print(cases, "disks,", covers, "states,", claims, "predicted-state checks")


if __name__ == '__main__':
    main()
