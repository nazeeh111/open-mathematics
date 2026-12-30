"""Check the two heptagon constructions, with all zeros kept as zeros."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
from nonagon import check

S = ("1456+ 0146- 0134- 0123-",
     "A134 B034 B046 A016 B012 A123 B023 0123 0134 0146 1456 A156 B456 A145")
T = ("0146- 0134- 0123- 0456-",
     "A134 B034 0134 0123 B023 A123 B012 A016 B056 A456 B045 0456 0146 A146")


@lru_cache(None)
def prefixes():
    rows = {(0,)*5}
    for s in (-1, 1):
        for i in range(6):
            rows.add((s,)*i+(-s,)*(5-i))
        for i in range(5):
            rows.add((s,)*i+(0,)+(-s,)*(4-i))
    return {r[:j] for r in rows for j in range(1,6)}


def admissible(m):
    # Extend by the last site. In a packet containing that site the
    # old sign comes first, and the other four signs are in triple order.
    if m == 3:
        yield {}
        return
    triples = list(combinations(range(m-1), 3))
    for previous in admissible(m-1):
        rules = {t:[] for t in triples}
        for q, start in previous.items():
            row = list(combinations(q, 3))
            for j, last in enumerate(row):
                rules[last].append((start, row[:j]))
        next_sign = {}

        def extend(idx):
            if idx == len(triples):
                yield previous | {t+(m-1,):s for t,s in next_sign.items()}
                return
            t = triples[idx]
            for v in (-1, 0, 1):
                if all((s,)+tuple(next_sign[u] for u in earlier)+(v,) in prefixes()
                       for s,earlier in rules[t]):
                    next_sign[t] = v
                    yield from extend(idx+1)
            next_sign.pop(t, None)

        yield from extend(0)


def requirements():
    for tag, (moves, order) in (("S", S), ("T", T)):
        check(7, (moves, order))
        for i in range(7):
            for d in (1,-1):
                for eps in (1, -1):
                    req = []
                    for op in moves.split():
                        v = tuple((i+d*int(c))%7 for c in op[:4])
                        inv = sum(a>b for a,b in combinations(v, 2))
                        req.append((tuple(sorted(v)), eps * (-1)**inv *
                                    (1 if op[4]=="+" else -1)))
                    yield tag, req


if __name__ == "__main__":
    tests = list(requirements())
    counts = Counter()
    # Each group of four tests for a start visits the two pure rotations first.
    rot=[(tag,req) for j,(tag,req) in enumerate(tests) if j%4<2]
    assert len(rot)==28
    tally=Counter()
    for w in admissible(7):
        if not any(w.values()):
            counts["flat"] += 1
            continue
        winner = next((tag for tag,req in tests
                       if all(w[q] == s for q,s in req)), None)
        assert winner is not None
        counts[winner] += 1
        hits={(tag,(j//2)%7,(-1)**j) for j,(tag,req) in enumerate(rot)
              if all(w[q]==s for q,s in req)}
        if any(tag=="S" for tag,i,s in hits):
            tally["S"]+=1
        else:
            assert any(("T",(i+1)%7,-s) in hits for tag,i,s in hits)
            tally["T"]+=1
        if all(w.values()):
            counts["uniform"] += 1
    assert counts == {"flat":1, "S":67340, "T":1064, "uniform":7686}
    assert tally=={"S":59948,"T":8456}
    print("Heptagon", dict(counts))
    print("Using rotations without reflection",dict(tally))
