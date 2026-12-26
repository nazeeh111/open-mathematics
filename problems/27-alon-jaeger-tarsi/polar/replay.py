"""Rebuild the finite searches and verify every output row, using only Python and C++17."""

import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent

FOUR = [
    [13, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [13, 5, 0, 1, 57553, 3, 0, 0, 0, 3, 0],
    [14, 5, 0, 3, 3085273, 333, 0, 0, 0, 85, 248],
    [14, 6, 0, 8, 18957222, 327605, 525, 19650, 27982, 109956, 169492],
    [14, 6, 1, 2, 4415689, 311, 43, 96, 55, 117, 0],
]
THREE = [
    [22233333, 1488, 1488, 0],
    [22233334, 29568, 29568, 0],
    [22333333, 17136, 17136, 0],
    [12333334, 8880, 8800, 80],
]
GROUPS = [
    [2, 31, 25, 771, 3505],
    [3, 1259, 527, 12890, 18675],
    [4, 20595, 3741, 63417, 15034],
    [5, 127446, 6439, 41495, 1361],
    [6, 192963, 4036, 1166, 0],
    [17, 31, 119, 0, 0],
    [18, 31, 2261, 156, 0],
] + [
    [18, i, n, 0, 0]
    for i, n in enumerate([
        308, 308, 478, 315, 315, 313, 308, 478, 478, 308, 313,
        315, 315, 315, 315, 313, 315, 185, 185, 315, 315, 315,
        185, 313, 185, 313, 313, 315, 185, 185, 315,
    ])
]
SUPPORTS = {
    13: [0, 0, 0, 0, 0, 0, 0, 611],
    14: [0, 13, 302, 3538, 15949, 28913, 22415, 7262, 832],
    15: [11, 545, 4329, 10561, 7943, 2690, 594, 78, 8, 1],
}


def check_plane(lines):
    left = {(13, 4): 611, (14, 4): 79224, (15, 4): 26760, (15, 5): 26760}
    for i, (n, counts) in enumerate(SUPPORTS.items()):
        header = f"length {n}, shapes {sum(counts)} by support"
        if lines[i] != header + " " + " ".join(map(str, counts)):
            raise ValueError(lines[i])
    for line in lines[3:]:
        match = re.fullmatch(
            r"length (\d+), codim (\d+), seed \d+, input (\d+), nodes (\d+), deferred (\d+)",
            line,
        )
        if not match:
            raise ValueError(line)
        n, c, size, nodes, deferred = map(int, match.groups())
        if left[n, c] != size or not size or nodes < size or deferred > size:
            raise ArithmeticError(line)
        left[n, c] = deferred
    if any(left.values()):
        raise ArithmeticError(left)


def check(name, lines):
    if name == "plane":
        return check_plane(lines)
    rows = [list(map(int, line.split())) for line in lines]
    expected = {"four": FOUR, "groups": GROUPS, "three": THREE}[name]
    if rows != expected:
        raise ArithmeticError(name)


def main():
    with TemporaryDirectory() as tmp:
        for name in ("three", "groups", "four", "plane"):
            binary = Path(tmp) / name
            subprocess.run([
                "c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-pedantic",
                str(ROOT / (name + ".cpp")), "-o", str(binary),
            ], check=True)
            print("Running", name, flush=True)
            result = subprocess.run([str(binary)], text=True, stdout=subprocess.PIPE, check=True)
            print(result.stdout, end="", flush=True)
            check(name, result.stdout.splitlines())
    print("All four searches verified.")


if __name__ == "__main__":
    main()
