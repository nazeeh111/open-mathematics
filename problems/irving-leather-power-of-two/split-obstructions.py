"""List balances of a most-balanced four-swap cut still permitting an excess."""
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
driver = runpy.run_path(str(here / "refined-four.py"))
condition = driver["condition"]
settings = condition.__globals__
settings["frontier_path"] = here / "six-cost-frontiers.txt"
settings["use_flow"] = True
balanced = driver["balanced"]
balanced["width"][:] = [min(cap, 252) for cap in balanced["width"]]
remaining = {}


def receive(stable_pairs, smaller, larger, upper):
    if stable_pairs >= 60 and upper > 268:
        remaining.setdefault(stable_pairs, []).append((smaller, larger, upper))


balanced["run"](condition, receive)
print("Possible costs of the smaller and larger sides of a most-balanced cut:")
for size, rows in sorted(remaining.items()):
    print(size, " ".join(f"{low}+{high}({bound})" for low, high, bound in rows))
