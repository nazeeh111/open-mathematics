"""Targeted area-preserving changes and two-by-b cases."""

from collections import Counter
from itertools import product
from random import Random

from audit_four_sides import BadCrop, compare, pieces, sample, shape


def balanced():
    """Local changes compensating a penetration change at another side."""
    a, b, W, H = 9, 10, 28, 27
    corners = ((1, 1), (8, 1), (1, 7), (8, 7))
    sides = (((0, 1), (1, 1)), ((0, 8), (1, 0)), ((0, 1), (1, 1)), ((1, 6), (0, 7)))
    seen = set()
    count = Counter()
    for dl, dr, ds, dn in product(range(-1, 2), repeat=4):
        for u in (
            (dl, dr, -dl, -dr, ds, dn, -dn, -ds),
            (dl, dr, ds, dn, -dr, -dl, -ds, -dn),
        ):
            sub = tuple(
                tuple((k, t + u[2 * i + j]) for j, (k, t) in enumerate(q))
                for i, q in enumerate(sides)
            )
            if any(
                t < 0 or t >= shape(a, b, k)[i // 2]
                for i, S in enumerate(sub)
                for k, t in S
            ):
                continue
            if sub in seen:
                continue
            seen.add(sub)
            assert (
                sum(w * h for x, y, w, h in pieces(a, b, W, H, corners, sub))
                == W * H - 5 * a * b
            )
            orders, success, overlap = compare(a, b, W, H, corners, sub)
            count.update(
                boards=1,
                orders=orders,
                successful=success,
                overlap=overlap,
                no_solution=int(not success),
            )
    assert (
        count["boards"] == 102 and count["orders"] == 1632 and count["successful"] == 52
    )
    print("Area-preserving family", dict(count), flush=True)


def two():
    """Cover each pair of window dimensions below 2b for b=3,5,7."""
    rng = Random(390)
    count = Counter()
    for b in (3, 5, 7):
        for W, H in product(range(1, 2 * b), repeat=2):
            count.update(dimensions=1)
            for trial in range(1, 8):
                try:
                    corners, sides, mut = sample(2, b, W, H, rng, trial)
                except BadCrop:
                    count["through tile"] += 1
                    continue
                n, pos, overflow = compare(2, b, W, H, corners, sides)
                count.update(
                    boards=1,
                    orders=n,
                    successful=pos,
                    overlap=overflow,
                    mutations=int(mut),
                    varying=int(pos > 1),
                )
    print("Two by b family", dict(count), flush=True)


if __name__ == "__main__":
    balanced()
    two()
