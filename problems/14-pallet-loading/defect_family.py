"""Construct and verify the recursive separated-vacancy family."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Part:
    width: int
    height: int
    # Each child is (horizontal offset, vertical offset, earlier part index).
    children: tuple[tuple[int, int, int], ...] = ()
    tile: tuple[int, int] | None = None


@dataclass(frozen=True)
class Packing:
    a: int
    b: int
    parts: tuple[Part, ...]


def construct(exponent: int) -> Packing:
    """Build a packing with 2**exponent vacancies using shared subgraphs."""
    if exponent < 0:
        raise ValueError("exponent must be nonnegative")
    vacancies = 1 << exponent
    a, b = vacancies + 2, vacancies + 3
    product = a * b
    parts = [Part(1, 1)]

    def add(width, height, *, children=(), tile=None):
        parts.append(Part(width, height, children, tile))
        return len(parts) - 1

    def window(left, right, bottom, top, center_width, center_height, ids):
        lower_left, lower_right, upper_right, upper_left, center = ids
        return add(
            left + center_width + right,
            bottom + center_height + top,
            children=(
                (0, 0, lower_left),
                (left + center_width, 0, lower_right),
                (left, bottom + center_height, upper_right),
                (0, bottom, upper_left),
                (left, bottom, center),
            ),
        )

    # product + 1 = a*a + b. Each of the two bands is a brick grid.
    left_band = add(a * a, product, tile=(a, b))
    right_band = add(b, product, tile=(b, a))
    horizontal = add(
        product + 1, product, children=((0, 0, left_band), (a * a, 0, right_band))
    )
    bottom_band = add(product, a * a, tile=(b, a))
    top_band = add(product, b, tile=(a, b))
    vertical = add(
        product, product + 1, children=((0, 0, bottom_band), (0, a * a, top_band))
    )
    previous = window(
        product, product, product, product, 1, 1,
        (horizontal, vertical, horizontal, vertical, 0),
    )
    if exponent:
        center = add(b, a, tile=(b, a))
        for _ in range(exponent):
            width, height = parts[previous].width, parts[previous].height
            filler = add(width - b, height + a, tile=(a, b))
            previous = window(
                width - b, width - b, height, height, b, a,
                (previous, filler, previous, filler, center),
            )
    return Packing(a, b, tuple(parts))


def verify(packing: Packing) -> tuple[int, int]:
    """Check each distinct part once and return its root's tile and vacancy counts."""
    a, b = packing.a, packing.b
    if a <= 0 or b <= 0 or not packing.parts:
        raise ValueError("invalid packing")
    counts = []
    for index, part in enumerate(packing.parts):
        width, height = part.width, part.height
        if width <= 0 or height <= 0:
            raise ValueError("invalid part dimensions")
        if part.tile is not None:
            w, h = part.tile
            if (
                part.children or (w, h) not in ((a, b), (b, a))
                or width % w or height % h
            ):
                raise ValueError("invalid tile grid")
            counts.append(((width // w) * (height // h), 0))
            continue
        if not part.children:
            if (width, height) != (1, 1):
                raise ValueError("invalid vacancy")
            counts.append((0, 1))
            continue

        boxes = []
        area = tiles = vacancies = 0
        for x, y, child in part.children:
            if not 0 <= child < index:
                raise ValueError("child must precede parent")
            child_part = packing.parts[child]
            right, top = x + child_part.width, y + child_part.height
            if not (0 <= x < right <= width and 0 <= y < top <= height):
                raise ValueError("child outside parent")
            for other_x, other_y, other_right, other_top in boxes:
                if max(x, other_x) < min(right, other_right) and max(y, other_y) < min(top, other_top):
                    raise ValueError("overlapping children")
            boxes.append((x, y, right, top))
            area += child_part.width * child_part.height
            child_tiles, child_vacancies = counts[child]
            tiles += child_tiles
            vacancies += child_vacancies
        if area != width * height or tiles * a * b + vacancies != area:
            raise ValueError("children do not partition parent")
        counts.append((tiles, vacancies))
    return counts[-1]


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("exponent", type=int)
    args = parser.parse_args()
    packing = construct(args.exponent)
    root = packing.parts[-1]
    tiles, vacancies = verify(packing)
    print(f"A={root.width} B={root.height} a={packing.a} b={packing.b}")
    print(f"tiles={tiles} vacancies={vacancies} distinct_parts={len(packing.parts)}")
