"""Emit the margins and upper-triangular transform weights from final JSON certificates."""
import json
import sys
from itertools import combinations_with_replacement
from pathlib import Path

for name in sys.argv[1:]:
    cert = json.loads(Path(name).read_text())
    n = cert["n"]
    assert not cert["profiles"]
    weights = iter(cert["y"])
    for family, coords in [
        ("margin", ((k,i) for k in range(2) for i in range(n+1))),
        ("dual", combinations_with_replacement(range(n+1), 2))
    ]:
        print(f"def {family}{n} : Nat → Nat → Int")
        for i,j in coords:
            w = next(weights)
            if w:
                print(f"  | {i}, {j} => {w}")
        print("  | _, _ => 0")
    assert next(weights, None) is None
    print(f"def scale{n} : Int := {cert['scale']}")
    print(f"def lower{n} : Int := {cert['lowerNumerator']}")
    print(f"def zeros{n} : List (Nat × Nat × Nat) := " + str([tuple(z) for z in cert["zeros"]]))
