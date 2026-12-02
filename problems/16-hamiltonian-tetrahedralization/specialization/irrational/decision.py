"""Decide Hamiltonian tetrahedralization for a hull with real algebraic coordinates.

JSON input gives a square-free defining polynomial, an open rational isolating
interval, and vertices as affine triples. Polynomial coefficients are in
ascending order. A coordinate can be a rational number or a polynomial in the
selected root. Write noninteger rationals as strings.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

ORACLE = run_path(str(Path(__file__).resolve().parents[2] / "obstruction" / "enumerate.py"))


def rational(value):
    if type(value) not in (int, str, Fraction):
        raise ValueError("rational coefficients must be integers or quoted rationals")
    return Fraction(value)


def trim(p):
    values = list(p)
    while values and values[-1] == 0:
        values.pop()
    return tuple(values)


def polynomial(value):
    return trim(map(rational, value if isinstance(value, (list, tuple)) else [value]))


def add(p, q, sign=1):
    result = list(p) + [0] * max(0, len(q) - len(p))
    for i, coefficient in enumerate(q):
        result[i] += sign * coefficient
    return trim(result)


def mul(p, q):
    if not p or not q:
        return ()
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i+j] += a*b
    return trim(result)


def remainder(p, q):
    result = list(p)
    while len(result) >= len(q):
        power = len(result) - len(q)
        factor = Fraction(result[-1], q[-1])
        for i, coefficient in enumerate(q):
            result[power + i] -= factor * coefficient
        while result and not result[-1]:
            result.pop()
    return tuple(result)


def at(p, x):
    result = 0
    for a in reversed(p):
        result = result * x + a
    return result


def signum(x):
    return (x > 0) - (x < 0)


def variations(sequence, x):
    signs = [signum(at(p, x)) for p in sequence]
    nonzero = [s for s in signs if s]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))


class IsolatedRoot:
    def __init__(self, coefficients, interval):
        self.p = polynomial(coefficients)
        self.lo, self.hi = map(rational, interval)
        if len(self.p) < 2 or self.lo >= self.hi:
            raise ValueError("expected a nonconstant polynomial and open interval")
        if not at(self.p, self.lo) or not at(self.p, self.hi):
            raise ValueError("isolating endpoints must be outside the zero set")
        sequence = [self.p, tuple(i*a for i, a in enumerate(self.p) if i)]
        while rest := remainder(sequence[-2], sequence[-1]):
            sequence.append(tuple(-a for a in rest))
        if len(sequence[-1]) != 1:
            raise ValueError("the defining polynomial must be square-free")
        if variations(sequence, self.lo) - variations(sequence, self.hi) != 1:
            raise ValueError("the interval must contain exactly one real root")
        self.left_sign = signum(at(self.p, self.lo))
        self.cache = {}

    def refine(self):
        middle = (self.lo + self.hi) / 2
        sign = signum(at(self.p, middle))
        if sign == 0:
            self.lo = self.hi = middle
        elif sign == self.left_sign:
            self.lo = middle
        else:
            self.hi = middle

    def enclosure(self, q):
        low = high = 0
        for a in reversed(q):
            endpoints = [low*self.lo, low*self.hi, high*self.lo, high*self.hi]
            low, high = min(endpoints) + a, max(endpoints) + a
        return low, high

    def sign(self, q):
        q = remainder(q, self.p)
        if len(q) <= 1:
            return signum(q[0]) if q else 0
        if q in self.cache:
            return self.cache[q]
        low, high = self.enclosure(q)
        if low <= 0 <= high:
            if self.lo == self.hi:
                return signum(at(q, self.lo))
            a, b = self.p, q
            while b:
                a, b = b, remainder(a, b)
            # The gcd divides the square-free defining polynomial. Its sign
            # changes across this isolating interval exactly when it has the root.
            if signum(at(a, self.lo)) != signum(at(a, self.hi)):
                self.cache[q] = 0
                return 0
            while low <= 0 <= high:
                self.refine()
                low, high = self.enclosure(q)
        self.cache[q] = 1 if low > 0 else -1
        return self.cache[q]


def orientation_table(data):
    root = IsolatedRoot(data["polynomial"], data["interval"])
    points = [tuple(map(polynomial, row)) for row in data["vertices"]]
    if any(len(p) != 3 for p in points):
        raise ValueError("expected affine triples")
    signs = {}
    for labels in combinations(range(len(points)), 4):
        p, q, r, s = (points[v] for v in labels)
        u, v, w = [tuple(add(y, x, -1) for x, y in zip(p, t)) for t in (q, r, s)]
        det = ()
        for i in range(3):
            j, k = (i+1) % 3, (i+2) % 3
            det = add(det, mul(u[i], add(mul(v[j], w[k]), mul(v[k], w[j]), -1)))
        signs[labels] = root.sign(det)
    return len(points), signs


def validate_signs(n, signs):
    if set(signs) != set(combinations(range(n), 4)) or not set(signs.values()) <= {-1, 0, 1}:
        raise ValueError("expected a complete signed table of sorted quadruples")
    if not any(signs.values()):
        raise ValueError("expected full affine dimension three")


def signed_circuits(n, signs):
    # Every circuit extends to a five-set of rank four. On such a set the
    # alternating maximal minors give a generator of its one-dimensional kernel.
    circuits = set()
    for support in combinations(range(n), 5):
        coefficients = [(-1)**i * signs[support[:i]+support[i+1:]] for i in range(5)]
        left = tuple(v for v, a in zip(support, coefficients) if a > 0)
        right = tuple(v for v, a in zip(support, coefficients) if a < 0)
        if not left and not right:
            continue
        if min(len(left), len(right)) <= 1:
            raise ValueError("points must be distinct extreme vertices")
        circuits.add(tuple(sorted((left, right))))
    return circuits


def interior_triangles(n, signs):
    sides = defaultdict(set)
    for tet, sign in signs.items():
        if sign:
            for i in range(4):
                # Orient the sorted triangle followed by the omitted vertex.
                sides[tet[:i]+tet[i+1:]].add(sign * (-1)**(3-i))
    return {face for face, values in sides.items() if len(values) == 2}


def incompatible_cells(tets, circuits):
    contains = defaultdict(set)
    for i, cell in enumerate(tets):
        for size in (2, 3):
            for face in combinations(cell, size):
                contains[face].add(i)
    result = [set() for _ in tets]
    for x, y in circuits:
        a, b = contains[x], contains[y]
        for i in a:
            result[i].update(b)
        for i in b:
            result[i].update(a)
    return result


def verify_path(n, signs, path):
    """Verify an ordered certificate on a realized chirotope."""
    validate_signs(n, signs)
    circuits = signed_circuits(n, signs)
    cells = [tuple(sorted(cell)) for cell in path]
    if not cells or len(set(cells)) != len(cells) or any(not signs.get(t) for t in cells):
        raise ValueError("expected distinct full-dimensional cells")
    if any(incompatible_cells(cells, circuits)):
        raise ValueError("two cells intersect outside their common face")
    internal = interior_triangles(n, signs)
    counts = Counter(f for t in cells for f in combinations(t, 3))
    if any(count != (2 if f in internal else 1) for f, count in counts.items()):
        raise ValueError("exposed interior face or invalid face incidence")
    if any(len(set(a) & set(b)) != 3 for a, b in zip(cells, cells[1:])):
        raise ValueError("consecutive cells must share a triangle")
    return {"vertices": n, "tetrahedra": len(cells), "shared_face_steps": len(cells)-1}


def complex_from_signs(n, signs):
    """Compute compatibility and incidence for the unrestricted mesh enumerator."""
    validate_signs(n, signs)
    circuits = signed_circuits(n, signs)
    tets = [t for t in sorted(signs) if signs[t]]
    forbidden = incompatible_cells(tets, circuits)
    ids = set(range(len(tets)))
    compatible = [ids - row - {i} for i, row in enumerate(forbidden)]
    internal = interior_triangles(n, signs)
    incidence = defaultdict(set)
    interior = []
    for i, t in enumerate(tets):
        faces = set(combinations(t, 3)) & internal
        interior.append(faces)
        for f in faces:
            incidence[f].add(i)
    return tets, compatible, interior, incidence


def solve_signs(n, signs, *, first=False):
    """Run the unrestricted enumerator on a table from a realized configuration."""
    tets, compatible, interior, incidence = complex_from_signs(n, signs)
    counts = defaultdict(Counter)
    examined = positive = 0
    witness = None
    stopped = False
    for chosen in ORACLE["triangulations"](compatible, interior, incidence):
        path = ORACLE["path_in_dual"]([tets[i] for i in chosen])
        examined += 1
        counts[len(chosen)]["hamiltonian" if path else "nonhamiltonian"] += 1
        if path:
            positive += 1
            if witness is None:
                witness = path
            if first:
                stopped = True
                break
    if not examined:
        raise ValueError("no tetrahedralization on this sign table")
    return dict(hamiltonian=witness is not None, exhaustive=not stopped,
                triangulations_tested=examined, hamiltonian_meshes=positive,
                counts_by_tetrahedra=dict(sorted(counts.items())), path=witness)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("configuration", type=Path)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--all", action="store_true", help="enumerate every mesh even after finding a path")
    mode.add_argument("--verify-path", type=Path, help="JSON array of cells in path order")
    args = cli.parse_args()
    data = json.loads(args.configuration.read_text())
    n, signs = orientation_table(data)
    if args.verify_path:
        answer = verify_path(n, signs, json.loads(args.verify_path.read_text()))
    else:
        answer = solve_signs(n, signs, first=not args.all)
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
