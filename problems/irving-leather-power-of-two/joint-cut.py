"""Intersect the independently verified necessary conditions at each cut."""
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
partial = runpy.run_path(str(here / "partial-cells.py"))
balanced = runpy.run_path(str(here / "partial-cells-balance.py"))["driver"]()
capacity = runpy.run_path(str(here / "partial-cells-flow.py"))["available"]
partial["check_masks"]()
settings = partial["refined"]["condition"].__globals__
settings["frontier_path"] = here / "six-cost-frontiers.txt"
settings["use_flow"] = True
balanced["width"][:] = [min(252, value) for value in balanced["width"]]
balanced["run"](partial["condition"], short_pair_cut=True, capacity_test=capacity)
