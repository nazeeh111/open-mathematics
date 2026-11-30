"""Emit the explicit transition rows used by the independent full-state checker."""
import json
import sys
from verify import N, Q, transitions

clock, gate = transitions()
json.dump({"number_of_states": N, "target": Q, "a": gate, "b": clock},
          sys.stdout, separators=(",", ":"))
sys.stdout.write("\n")
