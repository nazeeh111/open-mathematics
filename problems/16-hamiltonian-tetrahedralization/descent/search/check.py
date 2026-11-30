"""Exact flip-ball check for a stacked claw with arm length three."""
from itertools import combinations

POINTS = [
    (0, 0, 0), (1000000, 0, 0), (0, 1000000, 0), (0, 0, 1000000),
    (384615, 230769, -5000), (528237, 343622, -4166), (355566, 422238, -4436),
    (384615, -5000, 307692), (565975, -4285, 324216), (329184, -4275, 501017),
    (-5000, 400000, 200000), (-5000, 450031, 350031), (-3473, 279423, 544131),
]
BASES = [(0, 1, 2), (1, 2, 4), (2, 4, 5), (0, 1, 3), (1, 3, 7),
         (3, 7, 8), (0, 2, 3), (2, 3, 10), (3, 10, 11)]


def volume(indices):
    a, b, c, d = (POINTS[i] for i in indices)
    x, y, z = [[p[i] - a[i] for i in range(3)] for p in (b, c, d)]
    return sum(x[i] * (y[(i+1) % 3] * z[(i+2) % 3]
                       - y[(i+2) % 3] * z[(i+1) % 3]) for i in range(3))


def initial_mesh():
    cells = [(0, 1, 2, 3)]
    for tip, base in enumerate(BASES, start=4):
        visible = []
        for face in combinations(range(tip), 3):
            sides = [volume((*face, v)) for v in range(tip) if v not in face]
            if min(sides) * max(sides) > 0 and sides[0] * volume((*face, tip)) < 0:
                visible.append(face)
        assert visible == [base]
        cells.append((*base, tip))
    return frozenset(cells)


def moves():
    for circuit in combinations(range(len(POINTS)), 5):
        cells = [circuit[:i] + circuit[i+1:] for i in range(5)]
        signs = [(-1)**i * volume(cell) for i, cell in enumerate(cells)]
        assert all(signs)
        positive = frozenset(c for c, s in zip(cells, signs) if s > 0)
        negative = frozenset(cells) - positive
        assert sorted((len(positive), len(negative))) == [2, 3]
        yield positive, negative
        yield negative, positive


def hamiltonian(mesh):
    cells = [set(t) for t in sorted(mesh)]
    full = (1 << len(cells)) - 1
    neighbors = [sum(1 << j for j, u in enumerate(cells) if len(t & u) == 3)
                 for t in cells]
    failed = set()

    def extend(current, remaining):
        if remaining == 0:
            return True
        if (current, remaining) in failed:
            return False
        options = remaining & neighbors[current]
        while options:
            step = options & -options
            if extend(step.bit_length() - 1, remaining ^ step):
                return True
            options ^= step
        failed.add((current, remaining))
        return False

    return any(extend(i, full ^ (1 << i)) for i in range(len(cells)))


def main():
    start = initial_mesh()
    flips = list(moves())
    layer = {start}
    seen = set(layer)
    for distance in range(4):
        hits = sum(hamiltonian(mesh) for mesh in layer)
        print(f"distance {distance}: {len(layer)} meshes, {hits} Hamiltonian")
        assert (hits > 0) == (distance == 3)
        if distance < 3:
            layer = {(mesh - old) | new for mesh in layer for old, new in flips
                     if old <= mesh} - seen
            seen.update(layer)


if __name__ == "__main__":
    main()
