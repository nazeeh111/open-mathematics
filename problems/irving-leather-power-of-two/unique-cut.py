"""Bound normalized markets having at most one four-swap cut."""
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
core = runpy.run_path(str(here / "balanced-four.py"))
core["width"][:] = [min(252, v) for v in core["width"]]
core["run"](unique_cut=True)
