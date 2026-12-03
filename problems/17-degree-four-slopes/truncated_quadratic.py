"""Verify a four-slope drawing of the quadratic truncated-polynomial Cayley graph."""
from pathlib import Path

from port_chain import proper

# Bit order: X, Y, XX, XY, YX, YY. The constant term is always one.
POSITIONS = {
    0: (-22, 26),
    1: (119, 26),
    2: (89, 137),
    4: (119, 126),
    5: (-22, 126),
    6: (115, 122),
    11: (170, 77),
    15: (34, 182),
    19: (115, 137),
    23: (89, 122),
    24: (38, 81),
    25: (59, 81),
    26: (34, 77),
    28: (59, 71),
    29: (38, 71),
    30: (170, 182),
    32: (126, 100),
    33: (147, 100),
    34: (15, -11),
    36: (147, 90),
    37: (126, 90),
    38: (151, 94),
    43: (96, 49),
    47: (70, 34),
    51: (151, -11),
    55: (15, 94),
    56: (66, 45),
    57: (207, 45),
    58: (70, 49),
    60: (207, 145),
    61: (66, 145),
    62: (96, 34),
}


def right_step(mask, letter, degree=2):
    # Multiplication by 1+letter toggles letter and appends it to
    # each nonzero monomial of degree below the truncation.
    new_terms = 1 << letter
    for prefix in range(2**degree - 2):
        if mask & (1 << prefix):
            new_terms |= 1 << (2 + 2*prefix + letter)
    return mask ^ new_terms


def verify(positions=POSITIONS, degree=2, expected=32):
    masks = [0]
    indices = {0: 0}
    edges = set()
    for mask in masks:
        for letter in (0, 1):
            neighbor = right_step(mask, letter, degree)
            if neighbor not in indices:
                indices[neighbor] = len(masks)
                masks.append(neighbor)
            edges.add(tuple(sorted((indices[mask], indices[neighbor]))))
    assert set(masks) == set(positions) and len(masks) == expected
    assert len(edges) == 2*expected
    points = [positions[mask] for mask in masks]
    assert proper(points, edges)
    for u, v in edges:
        dx = points[u][0] - points[v][0]
        dy = points[u][1] - points[v][1]
        assert dx == 0 or dy in (0, dx, -dx)
    print(f"Verified all {expected} vertices of truncation {degree} in four basic slopes.")


if __name__ == "__main__":
    verify()
    rows = Path(__file__).with_name("truncated_cubic_points.txt").read_text().splitlines()
    cubic = {mask: (x, y) for mask, x, y in (map(int, line.split()) for line in rows)}
    verify(cubic, degree=3, expected=128)
