"""Intersect the independently verified necessary conditions at each cut."""
from pathlib import Path
import runpy
import sys

here = Path(__file__).resolve().parent
partial = runpy.run_path(str(here / "partial-cells.py"))
balanced = runpy.run_path(str(here / "partial-cells-balance.py"))["driver"]()
capacity = runpy.run_path(str(here / "partial-cells-flow.py"))["available"]
partial["check_masks"]()
settings = partial["refined"]["condition"].__globals__
settings["frontier_path"] = here / "six-cost-frontiers.txt"
settings["use_flow"] = True
balanced["width"][:] = [min(252, value) for value in balanced["width"]]
remaining = {}
def record(e, s, larger, value):
    if e >= 60 and value > 268:
        remaining.setdefault(e, []).append(f"{s}+{larger}({value})")

aligned = "--align-head" in sys.argv
balanced["run"](partial["condition"], record if aligned else None, short_pair_cut=True,
                capacity_test=capacity, align_head=aligned)
if aligned:
    print("Possible costs of the smaller and larger sides of a most-balanced cut:")
    for e, cases in sorted(remaining.items()):
        print(e, *cases)
