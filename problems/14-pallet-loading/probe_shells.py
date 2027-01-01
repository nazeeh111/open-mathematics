"""Nested 3 by 4 panels with two holes and a long loop label."""

from argparse import ArgumentParser

from transport_copies import check
from transport_probes import Board, Projection, dumps, loads


def shell_data(m):
    check(type(m) is int and m >= 0)
    q = 6 << m
    x, y = 4 * (q + 1), 6 * q
    board = Board(12 * q + 5, 12 * q + 3, 3, 4, [(x, y, 1, 1), (x, y + 1, 1, 2)])
    # The first canonical path has q alternating vertical exponents.
    # The second path adds a single vertical unit on the left boundary.
    phrases = [(1, None, ((i + 1) % 3, 1 + i % 2)) for i in range(6)]
    if q > 6:
        phrases.append((q - 6, 0, None))
    one = (phrases, [(0, q, 0, 0), (0, q, 0, 1)])
    two = ([(1, None, (0, 3))], [(0, 0, 0, 0), (0, 1, 0, 0)])
    loop = [
        (0, 0),
        (x, 0),
        (x, y + 1),
        (x + 1, y + 1),
        (x + 1, y),
        (x, y),
        (x, 0),
        (0, 0),
    ]
    return board, dumps(board, [one, two]), loop


def verify(m):
    board, bits, loop = shell_data(m)
    q = board.q
    check((board.wall[2] * board.wall[3] - 3) == 12 * (12 * q * q + 8 * q + 1))
    first, second = loads(board, bits)
    w = first.query(loop)
    r = first.r
    check(r.length[w] == 4 * q + 5)
    for i in (0, 1, 2, q, q + 1, 2 * q - 1, 2 * q):
        check(r.letter(w, i) == ((0, 1) if i % 2 == 0 else (1, 1 + (i // 2) % 2)))
    check(r.letter(w, 2 * q + 4) == (0, 1))
    check(r.letter(w, 4 * q + 4) == (0, 2))
    u = second.query(loop)
    check(second.r.length[u] == 4)
    x, y, _, _ = board.holes[0]
    lower = Projection(first, 1, x, 0, y)
    check(lower.count == 3 * q // 2)
    for j in (0, 1, 2, 3, q // 2, q, lower.count - 2, lower.count - 1):
        expected = (1 + 2 * (j // 3) + int(j % 3 != 0)) % 3
        check(lower.phase(j) == expected)
    return board, bits, r.length[w], len(r.ancestors([w]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="include m=1024")
    cases = [0, 1, 4, 12, 32, 64]
    if parser.parse_args().large:
        cases.append(1024)
    for m in cases:
        board, bits, n, k = verify(m)
        length = f"{n} syllables" if m <= 64 else f"{n.bit_length()}-bit syllable count"
        print(f"q=6*2^{m} | {len(bits)} bits | {length} | {k} rules", flush=True)
