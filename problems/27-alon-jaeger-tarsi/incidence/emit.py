"""Write the numerical inputs for the Lean kernel replay to stdout."""

import json
from pathlib import Path


def emit(name):
    data = json.loads(Path(name + ".json").read_text())
    s, r, t, g, w, c = data["case"]
    print("def data" + name + " : System where")
    for k, v in zip(
        ("s", "r", "t", "g", "w", "c", "scale"), (s, r, t, g, w, c, data["scale"])
    ):
        print(f"  {k} := {v}")
    print("  alpha := [")
    for u in range((s + 1) * (r + 1)):
        row = [
            (a, b, z, n)
            for (i, j, a, b, z), n in data["primal"]
            if i * (r + 1) + j == u
        ]
        print(
            "    ["
            + ",\n     ".join(map(str, row))
            + "]"
            + ("," if u < (s + 1) * (r + 1) - 1 else "]")
        )

    def convert(rule):
        return (
            "." + rule if isinstance(rule, str) else ".mask " + " ".join(map(str, rule))
        )

    print(
        "  beta := ["
        + ",\n           ".join(f"({convert(rule)}, {n})" for rule, n in data["bounds"])
        + "]"
    )
    print()


if __name__ == "__main__":
    print("import Types\n\nnamespace AJT.Incidence\nset_option maxRecDepth 10000\n")
    for name in ("f0", "f1", "f2", "f3", "eight", "seven"):
        emit(name)
    print("end AJT.Incidence")
