"""Exercise the constructive proof and replay the physical links of the strips."""
from random import Random
from pathlib import Path
import json

from route import State, mates, alternating, threshold, construct, surgery
from verify_mesh import verify
from example import make

if not __debug__:
    raise SystemExit("enable assertions")


def follow(s, rows):
    """Walk through each literal cycle, omitting only the prescribed edges."""
    x = list(s.x)
    pairs = s.pairs()
    for bits in rows:
        r = 2*s.m
        graph = [set() for _ in range(r)]
        for u in range(r):
            graph[u] = {(u-1) % r, (u+1) % r}
        for a, b in pairs:
            graph[2*a].add(2*b)
            graph[2*b].add(2*a)
        new = []
        for i, w in zip(x, bits, strict=True):
            v = (2*i + (1 if w else -1)) % r
            graph[2*i].remove(v)
            graph[v].remove(2*i)
            new.append(v//2)
        assert len(set(new)) == len(x)
        x = new
        seen, pairs = set(), []
        for a in x:
            u = 2*a+1
            if u in seen:
                continue
            assert len(graph[u]) == 1
            prev = -1
            while True:
                assert u not in seen
                seen.add(u)
                out = graph[u]-{prev}
                if not out:
                    break
                v, = out
                prev, u = u, v
            assert u % 2 and u//2 in x
            pairs.append(tuple(sorted((a, u//2))))
        assert len(seen) == r
    return sorted(pairs)


def trial(seed, count):
    rng = Random(seed)
    def dyck(n):
        if not n:
            return []
        b = 2*rng.randrange(n//2)+1
        return [b]+[v+1 for v in dyck(b-1)]+[0]+[v+1+b for v in dyck(n-b-1)]

    fail, done, checked = 0, 0, 0
    for k in (2, 3, 4, 5, 7, 11, 16, 25):
        n = 2*k
        for r in range(count):
            m = n+[1, 2, k, k+1, 2*k+1][r % 5]
            x = tuple(sorted(rng.sample(range(m), n)))
            y = tuple(sorted(rng.sample(range(m), n))) if r%2 else tuple(range(n))
            if r%3 == 0:
                p = tuple(dyck(n))
            elif r%3 == 1:
                a = list(range(n))
                rng.shuffle(a)
                p = mates(n, zip(a[::2], a[1::2]))
            else:
                a = list(range(1, n, 2))
                rng.shuffle(a)
                p = mates(n, zip(range(0, n, 2), a))
            s = State(m, x, p).reindex(r % n)
            q = tuple(dyck(n) if r%4 else reversed(range(n)))
            t = State(m, y, q)
            length = threshold(m, k)+rng.randrange(2)
            if (m+k)%2 and alternating(p) and s.chi()*(-1)**((k-1)*length % 2) != t.chi():
                try:
                    construct(s, t, length)
                except ValueError as e:
                    assert "parity" in str(e)
                    fail += 1
                else:
                    raise AssertionError("parity was ignored")
                i = next(i for i in range(n-1) if q[i] != i+1)
                t = State(m, y, surgery(q, i))
            rows = construct(s, t, length)
            assert len(rows) == length
            assert follow(s, rows) == t.pairs()
            checked += length
            done += 1
        print("paths", k, "cumulative constructions", done, flush=True)
    print("independently replayed layers", checked, "rejected by parity", fail)


def controls():
    pairs = [(0, 1), (2, 3)]
    s = State.read(5, pairs)
    assert State.read(5, iter(pairs)) == s
    for i in range(-8, 9):
        u = s.reindex(i)
        assert u == s.reindex(i % 4)
        assert u.pairs() == pairs and u.chi() == s.chi()
    original = json.loads(Path(__file__).with_name("example.json").read_bytes())
    assert make() == original
    assert verify(original) == (444, 879, 872)
    cases = []
    def add(field, v):
        cases.append(dict(original, **{field: v}))
    x = original["order"]
    add("order", x[1:])
    add("order", [x[0], x[0]]+x[2:])
    add("order", x[:29]+list(reversed(x[29:39]))+x[39:])
    add("contacts", original["contacts"][::-1])
    add("section", [0, 1, 2])
    pts = original["points"]
    add("points", [pts[2]]+pts[1:])
    add("points", [pts[0][:2]+[pts[0][2]+1]]+pts[1:])
    rows = original["cuts"]
    add("cuts", [str(1-int(rows[0][0]))+rows[0][1:]]+rows[1:])
    for case in cases:
        try:
            verify(case)
        except AssertionError:
            continue
        raise AssertionError("bad mesh certificate accepted")
    print("mutations rejected", len(cases))


if __name__ == "__main__":
    trial(20261227, 16)
    controls()
