"""Conditional bound when the normalized order-eight rotation poset has two full cuts."""

from functools import cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
core = runpy.run_path(str(HERE / "balanced-four.py"))
cross = core["cross"]
sparse = core["sparse"]
pairs = sparse["PAIR_MASKS"]
core["width"][:] = [min(252, x) for x in core["width"]]
width = core["width_cap"]
unique = {
    int(e) - 8: int(v)
    for line in (HERE / "unique-cut.txt").read_text().splitlines()
    if len(t := line.split()) == 2 and t[0].isdigit()
    for e, v in [t]
}
cap1 = lambda c: unique[min(c, 56)]


@cache
def conditional_score(d, v, h_upper, q3_upper, K):
    # K is the mask of initial units changed at the other cut.
    q2 = sum(v)
    if any(value > 3 and mask != K for value, mask in zip(v, pairs)):
        return -1
    if K in pairs and v[pairs.index(K)] not in (3, 4):
        return -1
    inside, base = core["triple_bounds"](d, v, 38)
    caps = base[:]
    for i in range(4):
        if K == (15 ^ (1 << i)):
            a = [x for m, x in zip(pairs, v) if not m & (1 << i)]
            caps[i] = (
                max(
                    (
                        row[7]
                        for row in core["six_rows"]
                        if all(x < row[k] for x, k in zip(a, (3, 5, 6)))
                    ),
                    default=0,
                )
                - 1
                - inside[i]
            )

    # Removing the selected, already-included marked swaps hits the original
    # antichain, and also hits the second one iff a shared swap is selected.
    def bound(S):
        cost = d + 2 * (4 - S.bit_count())
        return width(cost) if S & (15 ^ K) else cap1(cost)

    single_bounds = [bound(15 ^ (1 << i)) - 1 - inside[i] for i in range(4)]
    pidx = list(combinations(range(4), 2))
    pair_bounds = [
        bound(15 ^ (1 << i) ^ (1 << j))
        - 3
        - v[pairs.index(15 ^ (1 << i) ^ (1 << j))]
        - inside[i]
        - inside[j]
        for i, j in pidx
    ]
    triple_bounds = [
        bound(1 << i)
        - 7
        - sum(x for p, x in zip(pairs, v) if p & (1 << i))
        - sum(inside[j] for j in range(4) if i != j)
        for i in range(4)
    ]
    best = -1
    for h in range(1 + q2, h_upper + 1):
        a = [min(cap, b - h) for cap, b in zip(caps, single_bounds)]
        b = [min(a[i] + a[j], val - h) for (i, j), val in zip(pidx, pair_bounds)]
        t = [val - h for val in triple_bounds]
        if min(a + b + t) < 0:
            continue
        q = min(
            q3_upper,
            h - 1 - q2,
            sum(a),
            sum(t) // 3,
            *(a[i] + t[i] for i in range(4)),
            *(b[i] + b[5 - i] for i in range(3)),
        )
        best = max(best, h - 1 + 3 * q2 + q)
    return best


@cache
def tail_value(d, v, h, q, r):
    return max(
        (conditional_score(d, v, h, q, K) for K in range(1, 16) if K.bit_count() == r),
        default=-1,
    )


def run(rank_two=False):
    raw = cross["build"]()
    encoded = "\n".join(" ".join(map(str, row)) for row, *_ in raw)
    initial = sparse["initial_bound"]
    rows = [
        [initial(m, min(c, max(0, m * (m - 1) - max(0, 2 * m - 8)))) for c in range(49)]
        for m in range(8)
    ]
    rows.append([cap1(c) for c in range(49)])
    data = "\n".join(" ".join(map(str, r)) for r in rows) + "\n" + encoded
    out = subprocess.run(
        [HERE / "balanced-four-data.local", "38", HERE / "six-exact.txt"],
        input=data,
        text=True,
        capture_output=True,
        check=True,
    ).stdout.splitlines()
    heads = [{} for d in range(49)]
    tails = {r: [{} for d in range(49)] for r in (2, 3, 4)}

    def put(table, key, val):
        if val >= 0:
            table[key] = max(val, table.get(key, -1))

    for (_, v, cost, pat), line in zip(raw, out, strict=True):
        vals = list(map(int, line.split()))
        assert len(vals) == 3 * (49 - cost)
        for c in range(49 - cost):
            d = c + cost
            other, live, q3 = vals[3 * c : 3 * c + 3]
            h3 = min(width(d), other + min(live, width(c)))
            if max(v) <= 3:
                put(heads[d], (v, pat), core["head_score"](d, v, h3, q3, 38))
            for r in (2, 3, 4):
                h = min(cap1(d), other + min(live, cap1(c))) if r == 4 else h3
                put(tails[r][d], (v, pat), tail_value(d, v, h, q3, r))

    def expand(table):
        ans = {}
        for (v, p), value in table.items():
            for k in cross["joint_orbit"](v, p):
                put(ans, k, value)
        return ans

    heads = list(map(expand, heads))
    tails = {r: list(map(expand, ts)) for r, ts in tails.items()}

    @cache
    def join(a, b, r):
        H = heads[a]
        T = tails[r][b]
        best = 0
        for v, p in H:
            if p:
                continue
            for w, q in T:
                if q or core["room"](v, w) < 0:
                    continue
                x = H.get((v, cross["exhausted"](w)))
                y = T.get((w, cross["exhausted"](v)))
                if x is not None and y is not None:
                    best = max(best, 16 + x + y + sparse["mixed_term"](v, w))
        return best

    if rank_two:
        for r1, r2 in combinations_with_replacement((2, 3, 4), 2):
            best = 0
            arg = None
            for a in range(2 * r1, 49 - 2 * r2):
                for b in range(2 * r2, 49 - a):
                    H = tails[r1][a]
                    T = tails[r2][b]
                    if not H or not T:
                        continue
                    for v, p in H:
                        if p:
                            continue
                        for w, q in T:
                            if q or core["room"](v, w) < 0:
                                continue
                            lhs = H.get((v, cross["exhausted"](w)))
                            rhs = T.get((w, cross["exhausted"](v)))
                            if lhs is None or rhs is None:
                                continue
                            value = 16 + lhs + rhs + sparse["mixed_term"](v, w)
                            if value > best:
                                best = value
                                arg = (a, b, v, w)
            print(
                "rank-two changed marks",
                r1,
                r2,
                "upper",
                best,
                "costs and coefficient vectors",
                arg,
                flush=True,
            )
        return
    # a,b = unique outer costs. delta = the cost shift between the two cuts.
    spaces = {2: [4, 8], 3: [6, *range(8, 25)], 4: [8, *range(10, 49)]}
    for r in spaces:
        best = 0
        example = ()
        for delta in spaces[r]:
            for a in range(49 - delta):
                for b in range(a, 49 - delta - a):
                    cap = min(join(a, b + delta, r), join(b, a + delta, r))
                    if cap > best:
                        best = cap
                        example = (a, delta, b)
        print(
            "changed marks",
            r,
            "upper",
            best,
            "outer costs and shift",
            example,
            flush=True,
        )


if __name__ == "__main__":
    run("--rank-two" in sys.argv)
