"""Decorate nonterminal facets, certify every pulling apex and exhibit a two-path cone."""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, groupby, pairwise
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
seed = run_path(str(HERE / "traceable-boundary-example.py"))["build"]


def subpath(patch, entry, exit_side):
    (start,) = (t for t in patch if entry <= t)
    (end,) = (t for t in patch if exit_side <= t)

    def visit(order, remaining):
        if not remaining:
            return order if order[-1] == end else None
        if order[-1] != end:
            for t in sorted(remaining, key=sorted):
                if len(t & order[-1]) == 2:
                    route = visit(order + [t], remaining - {t})
                    if route:
                        return route
        return None

    answer = visit([start], set(patch) - {start})
    assert answer is not None
    return answer


def expand(order, replacements):
    result = []
    for i, t in enumerate(order):
        if t not in replacements:
            result.append(t)
        else:
            assert 0 < i < len(order) - 1
            result.extend(subpath(replacements[t], t & order[i - 1], t & order[i + 1]))
    assert len(result) == len(set(result)) and all(
        len(a & b) == 2 for a, b in pairwise(result)
    )
    return result


def build():
    source = seed()
    bases = [frozenset(t) for t in source["facets"]]
    cover = set(source["cover"])
    assert cover <= set(source["nonendpoints"])
    path = [bases[i] for i in source["path"]]
    original = set().union(*bases)
    label = len(original)
    assert original == set(range(label))
    disks, stacks, owners, major, private, tip_face = {}, {}, {}, set(), {}, {}
    for i, face in enumerate(bases):
        if i not in cover:
            owners[face] = i
            continue
        corners = sorted(face)
        opposite = list(range(label, label + 3))
        private.update((v, i) for v in opposite)
        label += 3
        disk = []
        for mask in range(1, 8):
            t = frozenset(
                opposite[j] if mask >> j & 1 else v for j, v in enumerate(corners)
            )
            disk.append(t)
            owners[t] = i
            if mask.bit_count() % 2:
                major.add(t)
                tip_face[label] = t
                stacks[t] = [
                    frozenset((*edge, label)) for edge in combinations(sorted(t), 2)
                ]
                label += 1
        disks[face] = disk
    first = expand(path, disks)
    assert set(first) == set(owners)
    final = expand(first, stacks)
    groups = {child: owners[t] for t in first for child in stacks.get(t, [t])}
    fs = sorted(groups, key=sorted)
    assert len(fs) == 2 * label - 4 and len(final) == len(fs) and set(final) == set(fs)
    index = {f: i for i, f in enumerate(fs)}

    def incidence(triangles):
        sides = defaultdict(list)
        for f in triangles:
            for side in combinations(sorted(f), 2):
                sides[side].append(f)
        return sides

    sides = incidence(fs)
    assert all(len(pair) == 2 for pair in sides.values())
    adjacent = {
        f: [
            other
            for edge in combinations(sorted(f), 2)
            for other in sides[edge]
            if other != f
        ]
        for f in fs
    }
    counts = Counter()
    runs_seen = Counter()
    best = None
    for q in range(label):
        surviving = {f for f in fs if q not in f}
        if q in tip_face:
            puncture = tip_face[q]
            assert puncture in major
            local = set(disks[bases[owners[puncture]]]) - {puncture}
            assert len(local & major) == len(local - major) == 3
            assert all(
                (a in major) != (b in major)
                for a, b in combinations(local, 2)
                if len(a & b) == 2
            )
            for a in local:
                for b in first:
                    if owners[a] != owners[b] and len(a & b) == 2:
                        assert a in major
            # Outside the missing triangle every other stack is a complete
            # three-cycle of surviving faces, hence can be contracted.
            assert surviving == {
                child for t in first if t != puncture for child in stacks.get(t, [t])
            }
            counts["stack tip"] += 1
        else:
            old = q in original
            i = next(i for i in sorted(cover) if q in bases[i]) if old else private[q]
            part = {f for f in surviving if groups[f] == i}
            leaves = {f for f in part if sum(g in surviving for g in adjacent[f]) == 1}
            contacts = sum(g in surviving - part for f in part for g in adjacent[f])
            assert (
                len(leaves) >= 2 and surviving - part and contacts <= (1 if old else 3)
            )
            if not old:
                assert {groups[f] for f in surviving} == set(range(len(bases)))
            counts["old corner" if old else "private octahedron vertex"] += 1
        runs = [
            list(block) for keep, block in groupby(final, lambda f: q not in f) if keep
        ]
        assert len(runs) >= 2
        runs_seen[len(runs)] += 1
        if best is None and len(runs) == 2:
            best = (q, [[index[f] for f in block] for block in runs])
    assert runs_seen[2] >= 8 and best is not None
    print(
        f"{label} vertices, {len(fs)} triangular facets, {len(final)} faces on boundary path"
    )
    print("All-apex obstruction classes:", dict(counts))
    print("Inherited two-path apices:", runs_seen[2], "; witness apex", best[0])
    return dict(
        facets=[sorted(f) for f in fs],
        path=[index[f] for f in final],
        groups=[groups[f] for f in fs],
        cone_apex=best[0],
        cone_paths=best[1],
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    data = build()
    if args.json:
        args.json.write_text(json.dumps(data, separators=(",", ":")) + "\n")
