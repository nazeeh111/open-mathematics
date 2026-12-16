"""Write literal integer data for the one-extra-form kernel calculation."""
from pathlib import Path
import json

root = Path(__file__).resolve().parents[1] / "extra15"


def table(values, n):
    if len(values) % n:
        raise ValueError(n)
    return [values[i:i+n] for i in range(0, len(values), n)]


def define(name, depth, data):
    ty = "Int"
    for i in range(depth):
        ty = f"List ({ty})"
    print(f"def {name} : {ty} :=", json.dumps(data))


print("import Std\nnamespace AJTExtra")
for k, name in ((16, "two"), (5, "three")):
    u, v, y = json.loads((root / (name + ".json")).read_text())
    define(name+"U", 1, u)
    define(name+"V", 2, table(v, k+1))
    define(name+"Y", 3, table(table(y, k+1), 17-k))
print("end AJTExtra")
