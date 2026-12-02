"""Generate and verify a simplicial inscribed hull carrying Perles' incidences."""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from decision import ORACLE, orientation_table, verify_path
from plane import LABELS, RICH_LINES, planar_points, verify_incidences

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Golden:
    """Exact a + b*phi with phi^2 = phi + 1."""
    a: Fraction = Fraction(0)
    b: Fraction = Fraction(0)

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Golden) else Golden(Fraction(value))

    def __add__(self, other):
        other = self.coerce(other)
        return Golden(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Golden(-self.a, -self.b)

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        other = self.coerce(other)
        ab = self.b * other.b
        return Golden(self.a * other.a + ab, self.a * other.b + self.b * other.a + ab)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        norm = other.a**2 + other.a * other.b - other.b**2
        return self * Golden((other.a + other.b) / norm, -other.b / norm)

    def __eq__(self, other):
        other = self.coerce(other)
        return self.a == other.a and self.b == other.b

    def coefficients(self):
        return [str(self.a), str(self.b)]


def lift(points, labels):
    cloud = [(Golden(), Golden(), Golden.coerce(1))]
    for x, y in points:
        u, v = 2*x + y, 3*y
        r = u*u + v*v
        cloud.append((2*u / (r+1), 2*v / (r+1), (r-1) / (r+1)))
    if any(sum(q*q for q in point) != 1 for point in cloud):
        raise ValueError("sphere equation failed")
    return {"polynomial": [-1, -1, 1], "interval": [1, 2],
            "labels": list("N" + labels),
            "vertices": [[q.coefficients() for q in p] for p in cloud]}


def build():
    phi = Golden(Fraction(0), Fraction(1))
    points = planar_points(phi)
    verify_incidences(points)
    # These three vertices enclose the nine planar points. A nonsingular
    # linear map removes unintended concyclicities before stereographic lift.
    outer = [(-7, -4), (9, -5), (1, 12)]
    points.extend((Golden.coerce(x), Golden.coerce(y)) for x, y in outer)
    return lift(points, "".join(LABELS) + "XYZ")


def check_hull(data):
    n, signs = orientation_table(data)
    labels = data["labels"]
    forced = {quad for line in RICH_LINES for quad in
              combinations(sorted(labels.index(v) for v in "N" + line), 4)}
    if {quad for quad, s in signs.items() if not s} != forced:
        raise ValueError("unexpected coplanarity")
    sides = {face: set() for face in combinations(range(n), 3)}
    for quad, sign in signs.items():
        for i in range(4):
            sides[quad[:i]+quad[i+1:]].add(sign * (-1)**(3-i))
    facets = [face for face, values in sides.items() if len(values - {0}) == 1]
    if len(facets) != 2*n-4 or any(0 in sides[f] for f in facets):
        raise ValueError("expected strictly supporting triangular facets")
    return n, signs, facets


def cone_path(n, facets):
    for apex in range(n):
        cells = [tuple(sorted((*f, apex))) for f in facets if apex not in f]
        path = ORACLE["path_in_dual"](cells)
        if path:
            return apex, [list(cell) for cell in path]
    raise ValueError("no Hamiltonian cone found")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the two generated JSON files")
    args = parser.parse_args()
    data = build()
    n, signs, facets = check_hull(data)
    apex, path = cone_path(n, facets)
    report = verify_path(n, signs, path)
    for name, value in (("inscribed.json", data), ("path.json", path)):
        target = HERE / name
        if args.write:
            target.write_text(json.dumps(value, separators=(",", ":")) + "\n")
        elif json.loads(target.read_text()) != value:
            raise ValueError(f"regenerated {name} differs from saved data")
    print(json.dumps({**report, "strict_facets": len(facets), "pole": apex,
                      "coplanar_quadruples": sum(s == 0 for s in signs.values())}))


if __name__ == "__main__":
    main()
