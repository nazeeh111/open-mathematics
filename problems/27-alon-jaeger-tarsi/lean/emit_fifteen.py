"""Export just the numerical inputs of the distance-eight certificates."""
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "small-covers"))
from check_distance import types, read

print("import Std\nnamespace AJTFifteen")
for name, key, size in [("nine","bound9",21), ("ten","bound10",23), ("splitY","split10-7",145)]:
    print(f"def {name} : List Int := {read(key,size)}")
print("def hist : List (List Int) :=", json.dumps(sorted(set().union(*(set(types(s)) for s in (2,3,4))))))
print("end AJTFifteen")
