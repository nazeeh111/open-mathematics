"""Nine finite points realizing Perles' nonrational planar incidences."""

from itertools import combinations


LABELS = tuple("ABCDEHVUW")
RICH_LINES = ("ABH", "CEH", "AEV", "BDV", "BCU", "ADU", "DEW", "ACW", "HVUW")


def planar_points(phi):
    """Return coordinates in LABELS order in the exact field containing phi."""
    zero = phi - phi
    one = zero + 1
    if phi * phi != phi + one:
        raise ValueError("expected a golden-ratio root")
    homogeneous = (
        (zero, zero, one), (one, zero, one), (phi, one, one),
        (one, phi, one), (zero, one, one), (one, zero, zero),
        (zero, one, zero), (one, phi, zero), (phi, one, zero),
    )
    # This rational projective change moves the four ideal points into the
    # affine chart. Its inverse in homogeneous coordinates sends z to z-x-y.
    points = []
    for x, y, z in homogeneous:
        denominator = z + x + y
        points.append((x / denominator, y / denominator))
    return points


def verify_incidences(points):
    """Compare every one of the 84 determinants with the nine rich lines."""
    if len(points) != len(LABELS):
        raise ValueError("expected nine planar points")
    for indices in combinations(range(len(points)), 3):
        (x, y), (u, v), (r, s) = (points[i] for i in indices)
        area = (u - x) * (s - y) - (v - y) * (r - x)
        labels = {LABELS[i] for i in indices}
        if (area == 0) != any(labels <= set(line) for line in RICH_LINES):
            raise ValueError(f"unexpected incidence at {sorted(labels)}")
