"""Generate one of 4^t folds for the even-width lower bound on poset covers."""

import argparse
from itertools import product

from closure import problem
from strip_join import hinges

BLOCKS = (
    (0, 1, 2, 5, 4, 3, 6, 7),
    (0, 1, 2, 5, 6, 7, 4, 3),
    (0, 5, 4, 1, 2, 3, 6, 7),
    (0, 5, 6, 7, 4, 1, 2, 3),
)


def make_grid(choices):
    if not choices or any(i not in range(4) for i in choices):
        raise ValueError("supply at least one choice, each from 0 to 3")
    n = 8 * len(choices)
    row_order = [
        8 * i + col for i, choice in enumerate(choices) for col in BLOCKS[choice]
    ]
    order = (
        row_order
        + [n + col for col in reversed(row_order)]
        + [2 * n + col for col in row_order]
    )
    labels = []
    for a, b, _ in hinges(3, n):
        r, c = divmod(a, n)
        forward = True
        if b == a + 1:
            # The last arrow joins this block to its successor.
            forward = ("+++--+++"[c % 8] == "+") != (r == 1)
        labels.append(str(int(not forward) ^ ((r + c) % 2)))
    return n, "".join(labels), order


def check():
    for order in BLOCKS:
        rank = {v: i for i, v in enumerate(order)}
        assert sorted(order) == list(range(8)) and rank[0] < rank[7]
        for j in (1, 3, 5):
            lo, hi = sorted((rank[j], rank[j + 1]))
            assert not any(lo < rank[v] < hi for v in (0, 7))
    for count in (1, 2, 3):
        seen = set()
        labels = make_grid((0,) * count)[1]
        for choices in product(range(4), repeat=count):
            n, actual, order = make_grid(choices)
            assert actual == labels and sorted(order) == list(range(3 * n))
            rank = {v: i for i, v in enumerate(order)}
            directed, pairs = problem(n, labels)
            assert all(rank[a] < rank[b] for a, b, _ in directed)
            assert all(
                not (
                    rank[a] < rank[c] < rank[b] < rank[d]
                    or rank[c] < rank[a] < rank[d] < rank[b]
                )
                for a, b, c, d in pairs
            )
            seen.add(tuple(order))
        assert len(seen) == 4**count
        print(f"Width {8 * count}: verified {len(seen)} distinct folding orders.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("choices", type=int, nargs="*")
    args = parser.parse_args()
    if args.check:
        check()
    else:
        n, labels, order = make_grid(args.choices)
        print(n, labels)
        print("layer order:", *order)
