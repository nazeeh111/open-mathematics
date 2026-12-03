"""Align the larger-outer-tail constraints of earliest and most-balanced cuts."""

from pathlib import Path
import runpy
import subprocess
import sys

here = Path(__file__).resolve().parent
baseline = runpy.run_path(str(here / "balanced-four.py"))
sparse = baseline["sparse"]
cross = baseline["cross"]
initial = baseline["initial"]
room = baseline["room"]
width_cap = baseline["width_cap"]
head_score = baseline["head_score"]
triple_bounds = baseline["triple_bounds"]
pairs = sparse["PAIR_MASKS"]


def local_shift_check():
    from itertools import permutations

    cycles = [p for k in (2, 3, 4) for p in permutations(range(4), k) if p[0] == min(p)]
    counts = {}

    def visit(cur, seen, cost):
        for last in ((1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)):
            if all((i, cur[j]) not in seen for i, j in enumerate(last)):
                counts[cost + 4] = counts.get(cost + 4, 0) + 1
        for cycle in cycles:
            nxt = cur[:]
            for j, i in enumerate(cycle):
                nxt[i] = cur[cycle[j - 1]]
            add = {(i, nxt[i]) for i in cycle}
            if seen.isdisjoint(add):
                visit(nxt, seen | add, cost + len(cycle))

    visit(list(range(4)), {(i, j) for i in range(4) for j in (i, i ^ 1)}, 0)
    assert counts == {4: 2, 8: 6}
    return counts


def eligible(counts, gap):
    if gap == 4:
        return max(counts) >= 3
    if gap == 6:
        return any(
            all(counts[j] for j, p in enumerate(pairs) if p & ~triple == 0)
            for triple in (7, 11, 13, 14)
        )
    return True


def run(
    refine=None,
    observe_split=None,
    short_pair_cut=False,
    capacity_test=None,
    align_head=False,
):
    raw = cross["build"]()
    payload = "\n".join(" ".join(map(str, encoded)) for encoded, *_ in raw)
    child = [1] * 57
    early_child = [child] * 25
    for f in reversed(range(8)):
        maximum = 8 * (7 - f)
        limits = max(0, maximum - 7)
        basic = [{} for _ in range(limits)]
        head = [{} for _ in range(limits)]
        side = [[{} for _ in range(limits)] for _ in range(25)]
        tail_keys = {}
        extra_tables = [{} for _ in range(limits)]
        for d in range(limits):
            for s in range(25):
                for gap in (4, 6):
                    h = s - gap
                    if h < 0 or h + d >= limits or s > (h + d) // 2:
                        continue
                    narrow = gap == 4 and d - s > min(24, max(0, 24 - 4 * f))
                    variant = (tuple(early_child[s][: d + 1]), narrow)
                    tail_keys[s, d, gap] = variant
                    extra_tables[d].setdefault(variant, {})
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
                    for (row, narrow), table in extra_tables[d].items():
                        q = (
                            min(q3, sum(triple_bounds(d, counts, triple)[1]))
                            if narrow
                            else q3
                        )
                        add(table, row[c], row[d], q)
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
            extra_tables = [
                {variant: expand(table) for variant, table in variants.items()}
                for variants in extra_tables
            ]
            side = [list(map(expand, row)) for row in side]

        def join(left, right, left_budget, right_budget, gap=-1):
            best = 0
            lvalues = [v for v, p in left if p == 0]
            rvalues = [v for v, p in right if p == 0 and eligible(v, gap)]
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
                    head_scores[w - tail] = value
                    prefix = max(prefix, value)
                if tail < 25:
                    earliest_values.append(prefix)
            if align_head:
                best = width_cap(c)
                prefix_head = []
                peak = 0
                for h in range(w // 2 + 1):
                    peak = max(peak, head_scores[h])
                    prefix_head.append(peak)
                for s, split in enumerate(splits):
                    # Gaps >=8 are bounded by the ordinary earliest-cut table.
                    earliest_head = prefix_head[s - 8] if s >= 8 else 0
                    candidates = [(head_scores[s - g], g) for g in (0, 4, 6) if g <= s]
                    for old, gap in sorted(candidates, reverse=True):
                        if old <= earliest_head or earliest_head >= split:
                            break
                        h = s - gap
                        d = w - h
                        table = (
                            side[s][d]
                            if gap == 0
                            else extra_tables[d][tail_keys[s, d, gap]]
                        )
                        value = join(head[h], table, h, d, gap)
                        earliest_head = max(earliest_head, min(old, value))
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
    partial = runpy.run_path(str(here / "partial-cells.py"))
    capacity = runpy.run_path(str(here / "partial-cells-flow.py"))["available"]
    partial["check_masks"]()
    baseline["width"][:] = [min(252, x) for x in baseline["width"]]
    print("Two changed marks, shift multiplicities:", local_shift_check(), flush=True)
    settings = partial["refined"]["condition"].__globals__
    settings["frontier_path"] = here / "six-cost-frontiers.txt"
    settings["use_flow"] = True
    remaining = {}

    def record(e, s, d, value):
        if e >= 60 and value > 268:
            remaining.setdefault(e, []).append((s, d, value))

    run(
        None if "--quick" in sys.argv else partial["condition"],
        observe_split=record if "--splits" in sys.argv else None,
        short_pair_cut=True,
        capacity_test=capacity,
        align_head=True,
    )
    if "--splits" in sys.argv:
        for e, entries in sorted(remaining.items()):
            print("Remaining splits", e, *entries)
