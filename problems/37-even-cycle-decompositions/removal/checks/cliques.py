"""Independent finite checks for clique replacement, using only the standard library."""
if not __debug__:
    raise RuntimeError("These tests require assertions enabled.")
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

q = tuple(range(4))
pairs = tuple(combinations(q, 2))
matchings = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
triangles = [tuple(e for e in pairs if x not in e) for x in q]

def partitions(vertices):
    v = tuple(vertices)
    for i in range(len(v) - 1):
        for part in combinations(v[1:], i):
            yield frozenset((v[0],) + part)

def cut(edges, side):
    return tuple(i for i, (u, v) in enumerate(edges) if (u in side) != (v in side))

def completions(degrees):
    # Every loopless edge multiset with these prescribed degrees.
    if not any(degrees.values()):
        yield ()
        return
    u = min(x for x in degrees if degrees[x])
    candidates = [x for x in degrees if x > u and degrees[x]]
    for neighbours in combinations_with_replacement(candidates, degrees[u]):
        next_degrees = degrees.copy()
        next_degrees[u] = 0
        for v in neighbours:
            next_degrees[v] -= 1
        if min(next_degrees.values()) >= 0:
            for tail in completions(next_degrees):
                yield tuple((u, v) for v in neighbours) + tail

def multigraphs():
    for w in range(2, 6):
        W = tuple(range(4, 4 + w))
        sides = tuple(partitions(q + W))
        parts = tuple(partitions(W))
        counts = Counter()
        # Sort the four joining ends by relabelling Q, keeping W labelled.
        for ends in combinations_with_replacement(W, 4):
            degrees = {v:4 - ends.count(v) for v in W}
            for ww in completions(degrees):
                H = pairs + tuple(zip(q, ends)) + ww
                cuts = []
                for side in sides:
                    c = cut(H, side)
                    if len(c) < 4:
                        break
                    if len(c) == 4:
                        cuts.append((side, c))
                else:
                    counts['H'] += 1
                    counts['repeated ends'] += int(len(set(ends)) < 4)
                    counts['parallel W edges'] += int(len(set(ww)) < len(ww))
                    for side, c in cuts:
                        if any(i < 6 for i in c):
                            assert len(side) in (1, 3 + w)
                            assert all(i < 10 for i in c)
                    failures = 0
                    for M in matchings:
                        J = ww + tuple((ends[u], ends[v]) for u, v in M)
                        if min(len(cut(J, S)) for S in parts) < 4:
                            failures += 1
                        else:
                            assert all(u != v for u, v in J)
                    assert failures <= 1
                    counts['one failure'] += failures
        print('W order', w, dict(counts))

def patterns():
    # a > 5 reduces to 4 or 5 by parity for these tests. In either case
    # a positive surviving clique count already forces a strict shortening.
    counts = Counter()
    for vals in product(range(3), repeat=6):
        m = dict(zip(pairs, vals))
        doubles = [e for e in pairs if m[e] == 2]
        if len(doubles) > 2 or (len(doubles) == 2 and not set.intersection(*map(set, doubles))):
            continue
        t = [sum(m[e] for e in T) for T in triangles]
        if min(t) == 0:
            continue
        s = sum(vals)
        for a in range(1, 6):
            length = a + s
            if length % 2 or length < (8 if doubles else 4):
                continue
            if any(v % 2 for v in t):
                choices = [x for x in q if t[x] % 2 and s > t[x]]
                assert choices
                assert all(length - t[x] >= 3 and (length - t[x]) % 2 for x in choices)
                if max(length - t[x] for x in choices) == 3:
                    assert a in (1, 2) and length <= 8
                    if a == 2:
                        assert all(s - v == 1 for v in t if v % 2)
                        neighbours = {u + v - x for x in choices for u, v in pairs if x in (u,v) and m[u,v]}
                        assert len(neighbours) >= 2
                    counts['triangle tie'] += 1
                else:
                    counts['triangle shorter'] += 1
            else:
                for forbidden in (None, 0, 1, 2):
                    options = []
                    for i, M in enumerate(matchings):
                        b = sum(m[e] for e in M)
                        if i != forbidden and b:
                            options.append(a + b)
                    assert options and max(options) >= 4 and all(p % 2 == 0 for p in options)
                    if max(options) == 4:
                        assert length <= 8
                        # A chord of W forbids a double in Q, and requires length >= 8.
                        assert not (a == 2 and not doubles and length >= 8)
                        counts['square tie'] += 1
                    else:
                        counts['square shorter'] += 1
    print('Label and exterior counts', dict(counts))

if __name__ == '__main__':
    patterns()
    multigraphs()
