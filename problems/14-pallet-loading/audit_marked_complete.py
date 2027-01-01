"""Compare full Lean verification with the original packing problem.

In mode 1 the source coordinates are present solely to check encoding.
Lean's accept receives only the five input integers and the bit stream.
The test never supplies a proposed completion.
"""

import subprocess
from collections import Counter
from itertools import product
from pathlib import Path

import marked_example
import marked_lines as ml
from audit_marked_lean import Cases, flatten, vector
from replay_marked import hole_filling, occupation

from audit_marked_bits import binary, serialize, unpack

if not __debug__:
    raise RuntimeError("Run the audit with assertions enabled")


def trial(W, H, a, b, n, grids=None, scale=1, swap=False):
    """Use boards that survive the verified kernel unchanged after normalization."""
    assert a < b and H <= W
    K = W * H - n * a * b
    d = 21 + 4 * K.bit_length()
    assert K > 0
    budget = 618 * K * K if H < 3 * a * b else 28230 * K**3
    tile = [a * scale, b * scale]
    if swap:
        tile.reverse()
    original = [W * scale + scale // 2, H * scale + scale - 1, *tile, n]
    assert list(ml.wk.normalize(*original)) == [W, H, a, b, n]
    if grids is None:
        grids = hole_filling(W, H, a, b, n, seed=W + H)
        assert grids
    cells = occupation((W, H, a, b, n), grids)
    boxes = sorted(set(cells.values()))
    holes = sorted(set(product(range(W), range(H))) - cells.keys())
    assert len(holes) == K
    marks = {x for x, y in holes}
    lines = []
    fixed = set()
    for x in range(W):
        tiles = sorted({r for (i, j), r in cells.items() if i == x}, key=lambda r: r[1])
        lines.append((0, H, [j for i, j in holes if x == i], tiles))
        if x in marks:
            fixed.update(tiles)
    typed = Cases()
    typed.sweeps(a, b, H, lines, marks)
    _, _, _, trace = unpack(list(map(int, typed.rows[0].split())))
    _, payload = serialize(d, H // (a * b), trace)
    bits = [
        bit for pair in holes for number in pair for bit in binary(number, d)
    ] + payload
    assert 2 * K * d <= len(bits) <= budget
    args = [1, *original, *flatten(boxes), *bits]
    # Accepted word, empty word, one surplus bit, one bit truncated.
    expected = [2, W, H, a, b, n, K, d, budget, *vector(bits), 1, 0, 0, 0, n]
    return args, expected, fixed, cells, original


def main(command=None, cwd=None):
    if command is None:
        command = ["lake", "env", "lean", "--run", "MarkedCompleteReplay.lean"]
        cwd = Path(__file__).resolve().parent / "lean"
    T, _ = marked_example.board()
    small = trial(5, 5, 2, 3, 4)
    tall = trial(19, 18, 2, 3, 54, [(0, 0, 3, 2, 6, 9)])
    cases = [
        small,
        trial(5, 5, 2, 3, 4, scale=2**600 + 5, swap=True),
        trial(17, 11, 2, 3, 31, T),
        trial(5, 4, 2, 3, 3),
        trial(7, 5, 3, 4, 2),
        trial(11, 11, 2, 3, 20),
        trial(13, 8, 2, 3, 17),
        trial(6, 5, 2, 3, 4, [(0, 0, 3, 2, 2, 2)], swap=True),
        tall,
        trial(24, 18, 2, 3, 71, [(0, 2, 3, 2, 1, 8), (3, 0, 3, 2, 7, 9)]),
    ]
    arithmetic = [
        ([1, 6, 6, 2, 3, 6], [1, 1, 0]),
        ([1, 5, 5, 2, 3, 5], [0, 0, 0]),
        ([1, 20101, 20302, 100, 101, 40406], [0, 0, 0]),
    ]
    raw_cases = [([2, 1, 1, 1, 1, 1], [1]), ([2, 7, 7, 2, 3, 9], [0])]
    for i in (0, 1, 4):
        req, _, _, _, original = cases[i]
        bits = req[6 + 4 * original[-1] :]
        raw_cases.extend(
            [([2, *original, *bits], [1]), ([2, *original, *bits, 0], [0])]
        )
    queries = [r[0] for r in cases + arithmetic + raw_cases]
    result = subprocess.run(
        command,
        cwd=cwd,
        text=True,
        input="".join(" ".join(map(str, q)) + "\n" for q in queries),
        capture_output=True,
        check=False,
    )
    if result.returncode:
        raise RuntimeError(
            (result.returncode, result.stderr[-1000:], result.stdout[-1000:])
        )
    out = [list(map(int, row.split())) for row in result.stdout.splitlines()]
    assert len(out) == len(queries), (len(out), len(queries))
    counts = Counter()
    for trial_data, actual in zip(cases, out):
        _, expected, fixed, cells, original = trial_data
        head = len(expected)
        assert actual[:head] == expected, (
            original,
            expected[:24],
            actual[:24],
            actual[head - 5 : head],
        )
        W, H, a, b, n = expected[1:6]
        body = actual[head:]
        assert len(body) == 4 * n
        returned = [tuple(body[i : i + 4]) for i in range(0, len(body), 4)]
        assert fixed <= set(returned)
        final = occupation((W, H, a, b, n), [(*r, 1, 1) for r in returned])
        assert cells.keys() == final.keys()
        k = ml.gcd(original[2], original[3])
        lifted = tuple(
            ml.wk.Grid(x * k, y * k, w * k, h * k, 1, 1) for x, y, w, h in returned
        )
        assert ml.wk.check_grids(ml.wk.Instance(*original), lifted)
        counts["nontrivial trials"] += 1
        counts["word bits"] += expected[9]
        counts["marked tiles"] += len(fixed)
        counts["found by finite search"] += n - len(fixed)
        counts["different completion"] += int(cells != final)
        counts["tall kernel"] += int(H >= 3 * a * b)
        print(
            f"{W} by {H} with {a} by {b} tiles | {expected[9]} bits | "
            f"{len(fixed)} fixed + {n - len(fixed)} recovered",
            flush=True,
        )
    for (_, expected), actual in zip(arithmetic + raw_cases, out[len(cases) :]):
        assert actual == expected, (actual, expected)
    print(dict(sorted(counts.items())))
    print("Accepted and rejected records match on all five-input checks.")


if __name__ == "__main__":
    main()
