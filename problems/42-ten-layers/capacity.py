"""Count words sorted by a two- or three-layer ending in the block model."""
from pathlib import Path
import subprocess
import tempfile

from projections import require


ROOT = Path(__file__).resolve().parent
TOTALS = (
    (1, 1, 2, 2, 1), (1, 1, 4, 4, 1), (2, 6, 7, 8, 2), (2, 12, 14, 16, 2),
    (6, 68, 15, 26, 2), (9, 194, 18, 46, 1), (12, 522, 21, 68, 2),
    (20, 1597, 27, 130, 3), (35, 5098, 28, 131, 6), (55, 16278, 32, 136, 8),
    (89, 47040, 35, 142, 2), (145, 149718, 40, 163, 1), (229, 452403, 42, 176, 2),
    (376, 1398483, 46, 202, 1), (612, 4310628, 49, 215, 2),
    (982, 13204395, 53, 259, 9), (1586, 40539528, 56, 260, 27),
    (2574, 124452294, 60, 280, 1),
)


def audit():
    build = ROOT / ".build"
    build.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=build, prefix="capacity-", delete=False) as dst:
        program = Path(dst.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT / "capacity.cpp"),
                        "-o", str(program)], check=True)
        expected = []
        for n, row in enumerate(TOTALS, 1):
            if n <= 7:
                expected.append(("direct", n, *row[2:4]))
            expected.append(("total", n, *row))
        with subprocess.Popen([str(program)], text=True, stdout=subprocess.PIPE) as child:
            for key, *numbers in expected:
                tag, *fields = child.stdout.readline().split()
                require(tag == key and list(map(int, fields)) == numbers,
                        f"ending count at {numbers[0]}")
                print("Capacity", tag, *numbers, flush=True)
            require(child.stdout.read() == "" and child.wait() == 0, "capacity enumeration")
    finally:
        program.unlink(missing_ok=True)


if __name__ == "__main__":
    audit()
