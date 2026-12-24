"""Translate the integer certificates to Lean inference steps."""
from pathlib import Path

root = Path(__file__).resolve().parent


def source(calibrated=False):
    lines = ["import Prophet58.PolarGrid", "",
             "/-! Explicit affine minorants for two cutoff problems. -/",
             "namespace Prophet58.Polar.Grid", ""]
    tasks = [(32, "lines.txt"), (34, "lines34.txt")]
    if calibrated:
        lines[2] = "/-! A two-choice minorant valid below the true separator at N = 160. -/"
        tasks = [(158, "lines158.txt")]
    for m, path in tasks:
        rows = (root/path).read_text().splitlines()
        def use(i):
            return "(.zero _ _)" if not i else "(.last _)" if i == 1 else f"row{m}_{i}"
        for i, row in enumerate(rows, 2):
            j, b, a, d, t, x, c = map(int, row.split())
            name = f"private theorem row{m}_{i}" if i <= len(rows) else f"theorem certificate{m}"
            lines += [f"{name} : Good {m} {j} {b} {x} {c} :=",
                      f"  .step {t} {use(a)} {use(d)} (by decide +kernel)", ""]
    return "\n".join(lines+["end Prophet58.Polar.Grid", ""])


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["calibrated"]:
        sys.stdout.write(source(calibrated=True))
    elif len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(source())
    else:
        sys.stdout.write(source())
