"""Emit the n=13 split-enumerator and profile equation multipliers from JSON."""
import json
import sys
from itertools import combinations_with_replacement, product
from pathlib import Path

cert = json.loads(Path(sys.argv[1]).read_text())
allowed = json.loads(Path(sys.argv[2]).read_text())
n = cert["n"]
assert n == 13
assert cert["profiles"]
print("def zeros13 : List (Nat × Nat × Nat) := " + str([tuple(z) for z in cert["zeros"]]))
y = iter(cert["y"])
for name, arity, keys in [
    ("margin13", 2, product(range(2),range(n+1))),
    ("dual13", 2, combinations_with_replacement(range(n+1),2)),
    ("moment13", 3, product(range(2),range(1,n+1),(1,2))),
]:
    print("def " + name + " : " + "Nat → " * arity + "Int")
    for key in keys:
        weight = next(y)
        if weight:
            print("  | " + ", ".join(map(str,key)) + " => " + str(weight))
    print("  | " + ", ".join("_" * arity) + " => 0")
assert next(y,None) is None
print(f"def scale13 : Int := {cert['scale']}")
print(f"def lower13 : Int := {cert['lowerNumerator']}")
print(f"def allowed13 : List (List Nat) := {allowed}")
