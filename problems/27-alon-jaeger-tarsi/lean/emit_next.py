"""Export the three numerical certificates used for the step to order 17."""
import ast
import json
from pathlib import Path

folder = Path(__file__).resolve().parents[1] / "dimension17"
tree = ast.parse((folder / "replay.py").read_text())
fn, = [a for a in tree.body if getattr(a, "name", None) == "ordinary"]
print("import Std\nnamespace AJTNext")
print("def weights26 : List Int :=", ast.literal_eval(fn.body[0].value))
for key, names in (("extra14", ("row14", "column15", "transform14")),
                   ("split-ten", ("row17", "triangle17"))):
    for name, data in zip(names, json.loads((folder / (key + ".json")).read_text()), strict=True):
        print(f"def {name} : List Int :=", data)
print("end AJTNext")
