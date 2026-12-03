"""Middle-cut score with rank-one and rank-two outward cut intervals."""

from functools import cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json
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
def conditional_score(d, v, h_upper, q3_upper, masks):
    q2 = sum(v)
    local_coefficients = ((0, 1, 2, 3), (3, 4), (6,))
    for pair, value in zip(pairs, v):
        multiplicity = masks.count(pair)
        if value not in local_coefficients[multiplicity]:
            return -1
    inside, base = core["triple_bounds"](d, v, 38)
    caps = base[:]
    for i in range(4):
        if 15 ^ (1 << i) in masks:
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

    def bound(S):
        cost = d + 2 * (4 - S.bit_count())
        surviving = sum(not (S & ~K) for K in masks)
        upper = (width, cap1, cap2)[surviving](cost)
        if not exact_ready or not surviving:
            return upper
        retained = [k for k in masks if not S & ~k]
        head = 2 * (retained[0].bit_count() - S.bit_count())
        if surviving == 1:
            return min(upper, exact_one[head][cost])
        lo = max(2, retained[1].bit_count() - retained[0].bit_count())
        hi = retained[1].bit_count()
        if len(masks) == 3:
            lo = hi = 2
        return min(upper, max(exact_two[r][head][cost] for r in range(lo, hi + 1)))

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
    h_upper = min(h_upper, bound(15))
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
def signatures(kind):
    if len(kind) == 1:
        return [(k,) for k in range(1, 16) if k.bit_count() == kind[0]]
    if kind == (2, 2, 4):
        return [
            (k, 15 ^ k, 15) for k in range(1, 16) if k.bit_count() == 2 and k < (15 ^ k)
        ]
    return [
        (a, b)
        for a in range(1, 16)
        for b in range(1, 16)
        if a.bit_count() == kind[0] and b.bit_count() == kind[1] and a & b == a
    ]


@cache
def type_score(d, v, h, q, kind):
    return max(
        (conditional_score(d, v, h, q, sig) for sig in signatures(kind)), default=-1
    )


@cache
def canonical(v):
    return min(sparse["orbit"](v))


def put(table, key, value):
    if value >= 0:
        table[key] = max(table.get(key, -1), value)


def expand(table):
    ans = {}
    for (v, pat), score in table.items():
        for key in cross["joint_orbit"](v, pat):
            put(ans, key, score)
    return ans


joint = {
    int(e) - 8: int(v)
    for line in (HERE / "joint-cut.txt").read_text().splitlines()
    if len(t := line.split()) == 2 and t[0].isdigit()
    for e, v in [t]
}
two = [min(252, joint[c]) for c in range(57)]


def cap2(cost):
    return two[min(56, cost)]


exact_one = [[0] * 57 for _ in range(9)]
exact_two = {r: [[0] * 57 for _ in range(9)] for r in (2, 3, 4)}
exact_ready = False


def run():
    global exact_ready
    exporting = "--export-survivor-caps" in sys.argv
    use_exact = exporting or "--exact-survivors" in sys.argv
    raw = cross["build"]()
    payload = "\n".join(" ".join(map(str, row)) for row, *_ in raw)
    initial = sparse["initial_bound"]
    rows = [
        [initial(m, min(c, max(0, m * (m - 1) - max(0, 2 * m - 8)))) for c in range(49)]
        for m in range(8)
    ] + [[cap2(c) for c in range(49)]]
    data = "\n".join(" ".join(map(str, row)) for row in rows) + "\n" + payload
    out = subprocess.run(
        [
            HERE / "balanced-four-data.local",
            "38",
            HERE / "six-exact.txt",
            HERE / "six-cost-frontiers.txt",
        ],
        input=data,
        text=True,
        check=True,
        capture_output=True,
    ).stdout.splitlines()
    summaries = [{} for _ in range(49)]
    for (_, v, cost, pat), line in zip(raw, out, strict=True):
        nums = list(map(int, line.split()))
        assert len(nums) == 3 * (49 - cost)
        for c in range(49 - cost):
            d = c + cost
            summaries[d].setdefault((v, pat), set()).add((c, *nums[3 * c : 3 * c + 3]))
    q1 = [(2,), (3,), (4,)]
    q2 = [*combinations_with_replacement((2, 3, 4), 2), (2, 2, 4)]
    tables = {}

    def build(kind):
        full = kind.count(4)
        F = (width, cap1, cap2)[full]
        tabs = []
        for d, states in enumerate(summaries):
            table = {}
            for (v, pat), options in states.items():
                # For a fixed key optimize only the nondominated H,q3 upper pairs.
                bestq = -1
                for h, q in sorted(
                    {
                        (min(F(d), other + min(live, F(c))), q)
                        for c, other, live, q in options
                    },
                    reverse=True,
                ):
                    if q <= bestq:
                        continue
                    bestq = q
                    if not kind:
                        if max(v) <= 3:
                            put(table, (v, pat), core["head_score"](d, v, h, q, 38))
                    else:
                        put(table, (v, pat), type_score(d, canonical(v), h, q, kind))
            tabs.append(expand(table))
        tables[kind] = tabs

    @cache
    def join(a, b, ka, kb):
        left = tables[ka][a]
        right = tables[kb][b]
        best = 0
        for v, p in left:
            if p:
                continue
            for w, q in right:
                if q or core["room"](v, w) < 0:
                    continue
                x = left.get((v, cross["exhausted"](w)))
                y = right.get((w, cross["exhausted"](v)))
                if x is not None and y is not None:
                    best = max(best, 16 + x + y + sparse["mixed_term"](v, w))
        return best

    build(())
    for kind in q1:
        build(kind)
    spaces = {2: [4, 8], 3: [6, *range(8, 25)], 4: [8, *range(10, 49)]}
    if use_exact:
        for a in range(49):
            for b in range(49 - a):
                val = join(a, b, (), ())
                for h in range(min(8, a) + 1):
                    tab = exact_one[h]
                    tab[8 + a + b] = max(tab[8 + a + b], val)
    exact = [0] * 57
    for (r,) in q1:
        for delta in spaces[r]:
            for a in range(49 - delta):
                for b in range(a, 49 - delta - a):
                    val = min(
                        join(a, b + delta, (), (r,)), join(b, a + delta, (), (r,))
                    )
                    c = 8 + a + b + delta
                    exact[c] = max(exact[c], val)
                    if use_exact:
                        for h in range(min(8, b) + 1):
                            tab = exact_two[r][h]
                            tab[c] = max(tab[c], val)
    for c in range(57):
        if c:
            exact[c] = max(exact[c], exact[c - 1])
        two[c] = min(two[c], max(cap1(c), exact[c]))
    exact_ready = use_exact
    if exact_ready:
        for tab in (*exact_one, *(t for tabs in exact_two.values() for t in tabs)):
            for c in range(1, 57):
                tab[c] = max(tab[c], tab[c - 1])
    conditional_score.cache_clear()
    type_score.cache_clear()
    print("At-most-two-cut budgets:", *two, flush=True)
    if exact_ready:
        join.cache_clear()
        for kind in q1:
            build(kind)
    if exporting:
        rank_two = [0] * 57
        for ka, kb in combinations_with_replacement(q1, 2):
            for a in range(2 * ka[0], 49 - 2 * kb[0]):
                for b in range(2 * kb[0], 49 - a):
                    c = 8 + a + b
                    rank_two[c] = max(rank_two[c], join(a, b, ka, kb))
        for c in range(1, 57):
            rank_two[c] = max(rank_two[c], rank_two[c - 1])
        result = {
            "exact_one": exact_one,
            "exact_two": exact_two,
            "rank_two": rank_two,
        }
        (HERE / "survivor-caps.json").write_text(
            json.dumps(result, separators=(",", ":")) + "\n"
        )
        return
    for kind in q2:
        build(kind)
    floors = {kind: 2 * kind[0] for kind in q1}
    floors.update({kind: 2 * (kind[0] + max(2, kind[1] - kind[0])) for kind in q2})
    by_rank = {3: [0] * 57, 4: [0] * 57}

    def summary(ka, kb):
        ret = (0, None)
        for a in range(floors[ka], 49 - floors[kb]):
            for b in range(floors[kb], 49 - a):
                val = join(a, b, ka, kb)
                target = by_rank[3 if len(ka) == 1 else 4]
                target[8 + a + b] = max(target[8 + a + b], val)
                if val > ret[0]:
                    ret = (val, (a, b))
        print(ka, kb, *ret, flush=True)
        return ret[0]

    print("Rank three", flush=True)
    print(
        "overall rank-three upper",
        max(summary(ka, kb) for ka in q1 for kb in q2),
        flush=True,
    )
    print("Rank four", flush=True)
    print(
        "overall rank-four upper",
        max(summary(ka, kb) for ka, kb in combinations_with_replacement(q2, 2)),
        flush=True,
    )
    if "--budgets" in sys.argv:
        for rank, by_cost in by_rank.items():
            for i in range(1, 57):
                by_cost[i] = max(by_cost[i], by_cost[i - 1])
            print("Rank", rank, "by stable-pair budgets 8 through 64:", *by_cost)


if __name__ == "__main__":
    run()
