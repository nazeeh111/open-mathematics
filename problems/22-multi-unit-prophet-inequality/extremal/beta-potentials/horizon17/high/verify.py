"""Replay the strict 17-to-18 comparison at capacity 14."""

import json
from pathlib import Path
from runpy import run_path


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    here = Path(__file__).resolve().parent
    potentials = run_path(str(here.parents[1] / "verify.py"))
    short, long = json.loads((here / "witnesses.json").read_text())
    assert [(row["k"], row["m"]) for row in (short, long)] == [(14, 3), (14, 4)]
    lower = potentials["bounds"](short)[0]
    upper = potentials["bounds"](long)[1]
    assert lower > upper
    display = potentials["display"]
    print(
        f"k=14: v17 >= {display(lower)}, v18 <= {display(upper, upward=True)}, "
        f"gap >= {display(lower - upper)}"
    )


if __name__ == "__main__":
    main()
