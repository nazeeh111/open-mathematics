"""Generate the inputs, or check their identity against the saved certificates.

The unit/ directories in this distribution are the authoritative integer
data. Regenerated trigonometric rows can vary by a last digit across systems.
Use an empty output directory to try freshly generated rows.
"""

import argparse
import json
import sys
from pathlib import Path

import numpy as np
from verify import need, read

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "design"))
from search import harmonic, paley


def cases():
    rng = np.random.default_rng(6182)
    for m in range(3, 8):
        x = rng.normal(size=(2 * m - 1, m))
        yield f"random-{m}", np.rint(10**5 * x).astype(int).tolist()
        if m >= 4:
            filename = "m5-refined" if m == 5 else f"m{m}"
            yield (
                f"free-{m}",
                read(HERE.parent / "certificates/frames" / f"{filename}.json")["rows"],
            )
        if m in (4, 5, 7):
            yield f"fourier-{m}", np.rint(10**13 * harmonic(m)).astype(int).tolist()
        if m == 7:
            yield f"paley-{m}", np.rint(10**13 * paley(m)).astype(int).tolist()


def check_or_save(out=None):
    count = 0
    for name, rows in cases():
        if out is not None:
            out.mkdir(exist_ok=True, parents=True)
            path = out / f"{name}.json"
            if not path.exists():
                with path.open("x") as f:
                    f.write(json.dumps({"rows": rows}) + "\n")
        else:
            path = HERE / "unit" / f"{name}.json"
        need(
            json.dumps(read(path)["rows"]) == json.dumps(rows),
            f"different input at {path}",
        )
        count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    print(check_or_save(parser.parse_args().output), "input arrays matched")
