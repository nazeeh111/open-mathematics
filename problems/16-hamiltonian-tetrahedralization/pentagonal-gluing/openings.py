"""Open the sphere at red and blue sites. No input tables are needed."""

from collections import defaultdict
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")
if len(sys.argv) > 2:
    raise SystemExit("Usage: python3 -B openings.py [path to blue-forests]")
default = Path(__file__).resolve().parents[1] / "blue-forests"
forest_path = Path(sys.argv[1] if len(sys.argv) == 2 else default).resolve(strict=True)
sys.path.insert(0, str(forest_path))

import check as forest
import chambers
import cycles
import expose
import red
import slots
import trigates
from tracks import bridge, minima, subset


def part_lists(rows, pure, back):
    """Open strips of weight at least three, with the cases giving each value."""
    heavy = minima(m for (n, _, _, h), row in rows.items()
                   if n == 3 and h == 2 for m in row)
    cases = defaultdict(list)
    for n, maps in pure.items():
        if n >= 3:
            for v in maps:
                cases[v].append(((n,), None))
    raw = set(heavy)
    for target, incoming in back.items():
        for context, m in incoming:
            v = forest.surround(context[0], m, context[1])
            assert bridge(v) == target
            cases[v].append(((context,), m))
            raw.add(v)
    assert len(minima(raw)) == 409
    base = minima(raw | set(cases))
    assert len(base) == 376
    print("Heavy", len(heavy), "nonpure", len(raw), "distinct strips", len(cases),
          "minima", len(base), flush=True)
    return base, heavy, cases


def main():
    forest.check_basic()
    profiles, _ = forest.pure_cases()
    children, _, _, back, live, initial = forest.contexts(profiles)
    labels = set(back) | set(initial)
    assert len(labels) == 825
    rows = red.prefixes(children)
    pure = {n: red.unclosed(n) for n in range(2, 12)}
    assert list(map(len, pure.values())) == [5, 16, 31, 14, 9, 5, 2, 11, 7, 6]
    print("Pure strip counts", list(map(len, pure.values())), flush=True)
    red_active = red.red(rows, pure, labels, back, initial)
    base, heavy, cases = part_lists(rows, pure, back)
    residual = cycles.refine(base, heavy, cases)
    blue_active = expose.exposures(residual, initial, back)
    permitted = labels - (live | red_active | blue_active)
    print("Available initial labels outside the three searches", len(permitted), flush=True)
    for n, row in profiles.items():
        if n >= 5:
            for v in row:
                assert any(subset(x, v) for x in permitted)
    for m in heavy:
        assert any(subset(x, bridge(m)) for x in permitted)
    chambers.check(base, permitted)
    expanded = slots.check(children, pure, labels, initial, back, permitted)
    trigates.check(expanded, pure)
    print("All red and blue openings and substitution products passed.")


if __name__ == "__main__":
    main()
