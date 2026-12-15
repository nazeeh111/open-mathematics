"""Export integer multipliers and local weight histograms for the Lean replay."""
from pathlib import Path
import ast
import json
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "small-covers"))
from three_counts import CASES, histograms


def define(name, value, ty="List Int"):
    print(f"def {name} : {ty} := {json.dumps(value)}")


print("import Std\nnamespace AJTHigher")
tree = ast.parse((root / "dimension16/replay.py").read_text())
fn, = [node for node in tree.body if getattr(node, "name", None) == "rank13"]
define("oneExtra", ast.literal_eval(fn.body[0].value))
u, v = json.loads((root / "dimension16/split-nine.json").read_text())
define("rows", u)
define("upper", v)
for n, t, d, goal, scale, c, _ in CASES:
    define(f"poly{n}", c)
data = json.loads((root / "small-covers/three_local.json").read_text())
for case_id in range(3):
    hs = sorted(histograms(case_id))
    define(f"hist{case_id}", hs, "List (List Int)")
    for rank in ((6, 7) if case_id == 0 else (6, 8)):
        length = 6 if case_id == 0 else 7
        define(f"y{rank}{case_id}", data[f"{rank}-{length}-{case_id}"])
print("end AJTHigher")
