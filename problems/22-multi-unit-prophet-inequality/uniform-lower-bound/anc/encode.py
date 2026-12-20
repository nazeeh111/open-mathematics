"""Check that the seven grids agree with their Lean 4 encodings."""
from pathlib import Path
from runpy import run_path
import sys

root = Path(__file__).resolve().parent
project = Path(sys.argv[1]) if len(sys.argv) > 1 else root/"lean"/"Prophet58"
grid = run_path(str(root/"grid.py"))
for m in range(13, 20):
    src = grid["source"](m, 32, 999999, 10**6, "tail"+str(m))
    family = "Channel" if m <= 14 else "Reach"
    path = project/(family+"Aff"+str(m)+".lean")
    if src.encode() != path.read_bytes():
        raise ValueError("modified affine certificate in "+path.name)
print("All seven affine grids agree with the Lean inputs")
