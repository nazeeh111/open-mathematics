"""Cut bounds using a most-balanced cut and an earliest interior cut."""

from functools import cache
from pathlib import Path
import runpy
import subprocess

here = Path(__file__).resolve().parent
sparse = runpy.run_path(str(here / "sparse-upper.py"))
missing = runpy.run_path(str(here / "missing-factor.py"))
cross = runpy.run_path(str(here / "cross-cells.py"))
initial = sparse["initial_bound"]
room = missing["missing_room"]
caps3 = runpy.run_path(str(here / "balanced-four-width.py"))["CAPS"]
width = [min(268, x, caps3.get(r, 268)) for r, x in enumerate(sparse["WIDTH3"])]


def width_cap(c):
    return width[c // 2]


pairs = sparse["PAIR_MASKS"]
six_rows = [
    tuple(map(int, line.split()))
    for line in (here / "six-exact.txt").read_text().splitlines()
]


@cache
def triple_bounds(cost, counts, triple_cap):
    # Each local interval is covered by two chains. Use the area bound proved
    # in sparse-width3.md for their incomparable pairs.
    r = min(12, cost // 2)
    u2 = max(
        1
        + a
        + b
        + min(a * b, 5 * a, 5 * b, b + 2 * max(0, a - 1), a + 2 * max(0, b - 1))
        for a in range(r + 1)
        for b in range(r - a + 1)
    )
    inside = []
    caps = []
    for i in range(4):
        included = [x for m, x in zip(pairs, counts) if not m & (1 << i)]
        cap = max(
            (
                row[7]
                for row in six_rows
                if all(x < row[k] for x, k in zip(included, (3, 5, 6)))
            ),
            default=0,
        )
        inside.append(sum(included))
        caps.append(min(u2, cap, triple_cap) - 1 - sum(included))
    return inside, caps


@cache
def head_score(cost, counts, h_upper, q3_upper, triple_cap):
    from itertools import combinations

    q2 = sum(counts)
    inside, caps = triple_bounds(cost, counts, triple_cap)
    best = -1
    for h in range(1 + q2, h_upper + 1):
        singles = [
            min(cap, width_cap(cost + 2) - h - 1 - inside[i])
            for i, cap in enumerate(caps)
        ]
        if min(singles) < 0:
            continue
        two = {}
        for i, j in combinations(range(4), 2):
            selected = 15 ^ (1 << i) ^ (1 << j)
            two[i, j] = min(
                singles[i] + singles[j],
                width_cap(cost + 4)
                - h
                - 3
                - counts[pairs.index(selected)]
                - inside[i]
                - inside[j],
            )
        if min(two.values()) < 0:
            continue
        three = [
            width_cap(cost + 6)
            - h
            - 7
            - sum(v for p, v in zip(pairs, counts) if p & (1 << i))
            - sum(inside[j] for j in range(4) if i != j)
            for i in range(4)
        ]
        if min(three) < 0:
            continue
        q = min(
            q3_upper,
            h - 1 - q2,
            sum(singles),
            sum(three) // 3,
            *(three[i] + singles[i] for i in range(4)),
            two[0, 1] + two[2, 3],
            two[0, 2] + two[1, 3],
            two[0, 3] + two[1, 2],
        )
        best = max(best, h - 1 + 3 * q2 + q)
    return best


def run(refine=None, observe_split=None, short_pair_cut=False, capacity_test=None, align_head=False, unique_cut=False):
    raw = cross["build"]()
    payload = "\n".join(" ".join(map(str, encoded)) for encoded, *_ in raw)
    child = [1] * 57
    early_child = [child] * 25
    if unique_cut:
        child = [width_cap(c) for c in range(57)]
        early_child = [child] * 25
    for f in ([0] if unique_cut else reversed(range(8))):
        maximum = 8 * (7 - f)
        limits = max(0, maximum - 7)
        basic = [{} for _ in range(limits)]
        head = [{} for _ in range(limits)]
        side = [[{} for _ in range(limits)] for _ in range(25)]
        restriction = None
        if limits:
            rows = [
                [
                    initial(
                        m, min(c, max(0, m * (m - 1) - (f + 1) * max(0, 2 * m - 8)))
                    )
                    for c in range(49)
                ]
                for m in range(8)
            ] + [child[:49]]
            restriction = refine(f, rows) if refine is not None else None
            triple = min(38, initial(6, min(24, max(0, 24 - 4 * f))))
            data = "\n".join(" ".join(map(str, row)) for row in rows) + "\n" + payload
            out = subprocess.run(
                [
                    here / "balanced-four-data.local",
                    str(triple),
                    here / "six-exact.txt",
                ],
                input=data,
                text=True,
                check=True,
                capture_output=True,
            ).stdout.splitlines()
            for (_, counts, cost, pattern), line in zip(raw, out, strict=True):
                key = (counts, pattern)
                numbers = list(map(int, line.split()))
                assert len(numbers) == 3 * (49 - cost)
                q2 = sum(counts)
                # First aggregate by raw two-unit vectors, then expand the unit permutations.
                for c in range(limits - cost):
                    d = cost + c
                    other, all_live, q3 = numbers[3 * c : 3 * c + 3]

                    def add(table, cap_all, cap_whole, triple_bound=q3):
                        h = min(child[d], cap_whole, other + min(all_live, cap_all))
                        score = h - 1 + 3 * q2 + min(triple_bound, h - 1 - q2)
                        table[key] = max(table.get(key, -1), score)

                    add(basic[d], child[c], child[d])
                    if max(counts) <= 3:
                        h = min(
                            child[d], width_cap(d), other + min(all_live, width_cap(c))
                        )
                        score = head_score(d, counts, h, q3, triple)
                        if score >= 0:
                            head[d][key] = max(head[d].get(key, -1), score)
                    for s in range(1 + min(d, limits - 1 - d)):
                        if short_pair_cut and d - s > 4 and 6 in counts:
                            continue
                        if d - s <= 8 or max(counts) <= 3:
                            local_q = q3
                            if d - s > min(24, max(0, 24 - 4 * f)):
                                local_q = min(
                                    q3, sum(triple_bounds(d, counts, triple)[1])
                                )
                            add(
                                side[s][d],
                                early_child[s][c],
                                early_child[s][d],
                                local_q,
                            )

            def expand(table):
                result = {}
                for (v, pattern), x in table.items():
                    for u in cross["joint_orbit"](v, pattern):
                        result[u] = max(result.get(u, -1), x)
                return result

            basic = list(map(expand, basic))
            head = list(map(expand, head))
            side = [list(map(expand, row)) for row in side]

        def join(left, right, left_budget, right_budget):
            best = 0
            lvalues = [v for v, p in left if p == 0]
            rvalues = [v for v, p in right if p == 0]
            for a in lvalues:
                for b in rvalues:
                    if room(a, b) < 4 * f:
                        continue
                    if capacity_test is not None and not capacity_test(f, a, b):
                        continue
                    x = left.get((a, cross["exhausted"](b)))
                    y = right.get((b, cross["exhausted"](a)))
                    if x is not None and y is not None:
                        if restriction is not None:
                            x = min(
                                x,
                                restriction[left_budget].get(
                                    (a, cross["exhausted"](b)), x
                                ),
                            )
                            y = min(
                                y,
                                restriction[right_budget].get(
                                    (b, cross["exhausted"](a)), y
                                ),
                            )
                            if hasattr(restriction[left_budget], "for_pair"):
                                x = restriction[left_budget].for_pair(a, b, x)
                                y = restriction[right_budget].for_pair(b, a, y)
                        best = max(best, 16 + x + y + sparse["mixed_term"](a, b))
            return best

        early = [[] for _ in range(25)]
        bounds = []
        for c in range(maximum + 1):
            w = c - 8
            best = width_cap(c)
            splits = []
            head_scores = {}
            if w >= 0:
                for s in range(w // 2 + 1):
                    if unique_cut:
                        split = join(head[s], head[w - s], s, w - s)
                    else:
                        split = join(basic[s], side[s][w - s], s, w - s)
                    splits.append(split)
                    best = max(best, split)
                    if observe_split is not None and f == 0 and not align_head:
                        observe_split(c + 8, s, w - s, split)
            prefix = width_cap(c)
            earliest_values = []
            for tail in range(max(25, w + 1)):
                if tail <= w:
                    value = join(head[w - tail], basic[tail], w - tail, tail)
                    head_scores[w-tail] = value
                    prefix = max(prefix, value)
                if tail < 25:
                    earliest_values.append(prefix)
            if align_head:
                best = width_cap(c)
                earliest_head = 0
                for s, split in enumerate(splits):
                    earliest_head = max(earliest_head, head_scores[s])
                    joint = min(split, earliest_head)
                    best = max(best, joint)
                    if observe_split is not None and f == 0:
                        observe_split(c + 8, s, w - s, joint)
            # Every actual cost-c profile admits both choices of cut whenever
            # it has width four. Prefix maxima then give bounds at cost <= c.
            exact = min(initial(8, c), best, prefix)
            bounds.append(max(bounds[-1] if bounds else 1, exact))
            for s, value in enumerate(earliest_values):
                exact_early = min(initial(8, c), value, exact)
                early[s].append(max(early[s][-1] if early[s] else 1, exact_early))
        assert all(a <= b for a, b in zip(bounds, bounds[1:]))
        child = bounds + [bounds[-1]] * (56 - maximum)
        early_child = [v + [v[-1]] * (56 - maximum) for v in early]
        print(
            "missing factors",
            f,
            "cost",
            maximum,
            "upper",
            bounds[-1],
            "large-side caps at small balances",
            *[v[-1] for v in early[:5]],
            flush=True,
        )
        if f == 0:
            for c, v in enumerate(bounds):
                print(c + 8, v)

    return child


if __name__ == "__main__":
    run()
