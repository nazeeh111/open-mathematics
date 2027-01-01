"""Independent path counts for the small examples and interval controls.

Run from the supplied directory with Python 3.10 or newer. No external
packages. The two basin examples use published reversal tables, checked
against the labelled path counts in the separate second-neighborhood replay.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")
HERE = Path(__file__).resolve().parent


def labels(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask -= low


def check(g):
    """Strong connectivity and primeness by closing every pair under distinguishers."""
    n = len(g)
    mask = (1 << n)-1
    assert all(0 <= r <= mask and not (r >> i & 1) for i, r in enumerate(g))
    for i, j in combinations(range(n), 2):
        assert (g[i] >> j & 1) + (g[j] >> i & 1) == 1
        seen = (1 << i) | (1 << j)
        while True:
            more = seen
            for v in labels(seen):
                more |= g[i] ^ g[v]
            if seen == more:
                break
            seen = more
        assert seen == mask
    for i in range(n):
        seen = 1 << i
        for _ in range(n):
            for j in labels(seen):
                seen |= g[j]
        assert seen == mask


def make(n):
    """Labels 0=x, 1=y. In both examples R is beaten by y and beats x."""
    q = n-2
    if n == 11:
        returns = {1, 2, 3, 5, 6}
        step = lambda i, j: (i < j) != (abs(i-j) == 2)
    else:
        assert n == 15
        returns = set(range(6))
        step = lambda i, j: (j-i) % q in {1, 3, 7, 8, 9, 11}
    g = [2, 0] + [0]*q
    for i in range(q):
        label = i+2
        if i in returns:
            g[1] |= 1 << label
            g[label] |= 1
        else:
            g[0] |= 1 << label
            g[label] |= 2
        for j in range(q):
            if j != i and step(i, j):
                g[label] |= 1 << (2+j)
    return g


def paths(g):
    """Propagate from every root with no rank restriction and never close."""
    n = len(g)
    result = {}
    for i in range(n):
        level = {(1 << i, i): 1}
        for j in range(n):
            result[i, j] = [0]*(n-2)
        for width in range(2, n+1):
            nxt = Counter()
            for (mask, j), count in level.items():
                for v in labels(g[j] & ~mask):
                    nxt[mask | (1 << v), v] += count
                    if width >= 3:
                        result[i, v][width-3] += count
            level = nxt
    return result


def returns(g):
    return {(i, j): (g[j] & ~g[i] & ~(1 << i))
            for i in range(len(g)) for j in labels(g[i])}


def small():
    lines = iter((HERE/"windows-counts.txt").read_text().splitlines())
    for n in (11, 15):
        g = make(n)
        check(g)
        assert next(lines).split() == ["n", str(n), "rows", *map(str, g)]
        base, total, *counts = next(lines).split()
        total, counts = int(total), list(map(int, counts))
        assert base == "base" and len(counts) == n-2 and sum(counts) == total
        p, r = paths(g), returns(g)
        assert all(sum(p[j, i][l] for i, j in r) == (l+3)*b
                   for l, b in enumerate(counts))
        assert next(lines).split() == ["tail", "head", "returns", "total", f"by_length_3_to_{n}"]
        changes = {}
        for _ in r:
            i, j, num, after, *by_length = map(int, next(lines).split())
            assert (i, j) not in changes and num == r[i, j].bit_count()
            assert by_length == [b+p[i, j][l]-p[j, i][l] for l, b in enumerate(counts)]
            assert sum(by_length) == after
            changes[i, j] = after-total
        dec = sum(t < 0 for t in changes.values())
        assert next(lines).split() == ["decreasing", str(dec), "tied", str(list(changes.values()).count(0))]
        assert dec and changes[0, 1] > 0
        first = r[0, 1].bit_count()
        other = max(r[e].bit_count() for e in r if e != (0, 1))
        assert first > other
        diff = [a-b for a, b in zip(p[0, 1], p[1, 0])]
        if n == 15:
            assert all(d > 0 for d in diff)
            # Count all words of each size from one fixed vertex of the core.
            core = [row >> 2 for row in g[2:]]
            words = paths(core)
            assert diff == [1, core[0].bit_count()] + [
                sum(words[0, j][h] for j in range(13)) for h in range(11)]
        else:
            assert diff[0] == -1
        print("prime", n, "total", total, "after 0>1", total+sum(diff),
              "returns", first, "runner-up", other, "decreasing", dec)
        print("change by length", *diff)
        e = min(changes, key=changes.get)
        print("one best reversal", *e, total+changes[e])
        survey(g, changes)
    assert next(lines, None) is None


def basin(n):
    src = (HERE/("score-basin-W.txt" if n == 18 else
                 "score-basin-harden-check.txt")).read_text().splitlines()
    rows = list(map(int, src[int(n == 18)].split()[1:]))
    assert len(rows) == n
    check(rows)
    base = int(src[int(n == 27)].split()[-1])
    rot = lambda v: 3*(v//3)+(v+1) % 3
    assert all(sum(1 << rot(w) for w in labels(rows[v])) == rows[rot(v)] for v in range(n))
    lines = src[2:] if n == 18 else (HERE/"score-basin-harden-all.txt").read_text().splitlines()
    changes = {}
    for line in lines:
        if not line[0].isdigit():
            continue
        i, j, *data, d = map(int, line.split())
        assert d == (data[0]-base if n == 18 else data[0]-1-data[1])
        for _ in range(3):
            assert (i, j) not in changes
            changes[i, j] = d
            i, j = rot(i), rot(j)
    assert set(changes) == set(returns(rows))
    assert all(changes[e] > 0 for e in changes if max(e) < 3)
    print("basin", n, "total", base, "reversals", len(changes),
          "decreasing", sum(x < 0 for x in changes.values()))
    survey(rows, changes)


def matching(rows, left):
    """Find disjoint crossing rises and certify the upper bound by a vertex cover."""
    paired = {}

    def dfs(i, seen):
        for j in labels(rows[i] & ~left):
            if j not in seen:
                seen.add(j)
                if j not in paired or dfs(paired[j], seen):
                    paired[j] = i
                    return True
        return False

    for i in labels(left):
        dfs(i, set())
    assert len(set(paired.values())) == len(paired)
    reach = set(labels(left))-set(paired.values())
    right = set()
    for i in list(reach):
        assert not dfs(i, right)
    cover = (set(labels(left))-reach-{paired[j] for j in right}) | right
    assert len(cover) == len(paired)
    assert all(i in cover or j in cover for i in labels(left) for j in labels(rows[i] & ~left))
    return len(paired)


def survey(g, changes):
    """All intervals in the indicated score order, including exterior endpoints."""
    n = len(g)
    arcs = returns(g)
    order = sorted(range(n), key=lambda v: (g[v].bit_count(), v))
    pref = [0]
    for v in order:
        pref.append(pref[-1] | (1 << v))
    widths = [matching(g, p) for p in pref]
    print("order", *order)
    print("matching at cuts", *widths)
    kinds, bad = Counter(), []
    for a, b in combinations(range(n+1), 2):
        mask = pref[b] ^ pref[a]
        k = max(1, *widths[a:b+1])
        scores = [2*(g[i] & mask).bit_count()+(mask >> i & 1) for i in range(n)]
        gap = max([0]+[scores[j]-scores[i] for i, j in arcs])
        nums = {e: (s & mask).bit_count() for e, s in arcs.items()}
        peak = max(nums.values())
        assert gap <= 2*peak <= 3*gap+16*k+8
        top = [e for e in nums if nums[e] == peak]
        passing = [e for e in top if changes[e] < 0]
        if not peak:
            kinds["empty"] += 1
        elif not passing:
            kinds["none"] += 1
            bad.append((b-a, a, b, peak, top, [changes[e] for e in top]))
        else:
            kinds["all" if len(passing) == len(top) else "mixed"] += 1
        if a == 0 and b == n:
            print("full I: k", k, "2g", gap, "R", peak, "maximum among failures",
                  max(nums[e] for e, d in changes.items() if d >= 0))
            print("maximizers (tail,head,change)", [(i,j,changes[i,j]) for i,j in top])
            if n in (18, 27):
                print("root (tail,head,returns,change)",
                      [(i,j,nums[i,j],changes[i,j]) for i,j in arcs if i < 3 and j < 3])
        else:
            assert b-a < (1 << 50)*k
    print("intervals", sum(kinds.values()), "all mixed none empty",
          *(kinds[v] for v in ("all", "mixed", "none", "empty")))
    if bad:
        print("longest failure (length,start,stop,R,arcs,changes)", max(bad))


def cuts():
    """Check the reconnections on abstract path pieces, without arithmetic."""
    table = [
        ("ab", "yb ax bs za"), ("AB", "yB Ax Bs zA"), ("dC", "yC ds Cx zd"),
        ("cdB", "yB cx ds Bc zd"), ("aDB", "yB ax Da Bs zD"),
        ("aBD", "yB ax BD Ds za"), ("BDA", "yB BA Ds Ax zD"),
        ("CDB", "yC Cx DB Bs zD"), ("DCB", "yC Cx DB Bs zD"),
        ("DBC", "yC Cx DB Bs zD"), ("cDB", "yB cx Dc Bs zD")]
    for pos, new in table:
        middle = "".join(i for i in pos if i.isupper())
        follows = dict(zip("s"+middle, middle+"z"))
        follows.update({i:i for i in pos if i.islower()})
        follows["x"] = "y"
        links = dict(pair for pair in new.split())
        assert set(links) == set("yz"+pos)
        v, used = "y", set()
        while v not in used:
            used.add(v)
            v = follows[links[v]]
        assert used == set(links) and v == "y"
    # Enumerate every relative order of A1,B2,C3,D4,C5,A6,B7.
    count = Counter()
    for order in permutations(range(1, 8)):
        at = order.index
        if any(at(i)<at(j) for i in [1, 6] for j in [2, 7]):
            count["AB"] += 1
        elif at(4)<at(2):
            count["direct"] += 1
        elif at(6)<at(4):
            count["reflected"] += 1
        else:
            i,j = (1,2) if at(4)<at(1) else (6,7)
            assert at(j)<at(4)<at(i) and j>i
            count["BDA"] += 1
    print("table", len(table), "orders", sum(count.values()), sorted(count.items()))


if __name__ == "__main__":
    cuts()
    small()
    for n in (18, 27):
        basin(n)
