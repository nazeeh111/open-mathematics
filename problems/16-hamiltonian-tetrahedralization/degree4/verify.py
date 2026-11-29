"""Verify a strict-coordinate degree-four local obstruction. Python standard library."""
from itertools import combinations


POINTS = {
    "a": (0, 0, 6), "c": (0, 0, -6), "b": (3, -6, 1), "p": (6, -3, 0),
    "q": (6, 3, 1), "d": (3, 6, -1), "h": (3, -5, 2), "k": (2, 2, 4),
    "x": (-2, 3, 0),
}
FROZEN = ("abph", "acpq", "adqk")
OLD_PATH = ("abph", "abcp", "acpq", "acdq", "adqk")
REPAIRED_PATH = ("abph", "abcp", "abcx", "acpx", "apqx", "cpqx", "cdqx", "adqx", "adqk")


def det(labels):
    a, b, c, d = [POINTS[v] for v in labels]
    u, v, w = ([y-x for x, y in zip(a, p)] for p in (b, c, d))
    return sum(u[i]*(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3]) for i in range(3))


def hull(labels):
    facets = set()
    for f in combinations(labels, 3):
        signs = {det((*f, v)) > 0 for v in labels if v not in f}
        if len(signs) == 1:
            facets.add(frozenset(f))
    volume = sum(abs(det(("a", *sorted(f)))) for f in facets)
    return facets, volume


def parts(labels):
    # Alternating four-point minors give the unique signed circuit on five labels.
    for five in combinations(labels, 5):
        positive = frozenset(v for i,v in enumerate(five)
                             if (-1)**i * det(five[:i]+five[i+1:]) > 0)
        negative = frozenset(five) - positive
        assert min(len(positive), len(negative)) >= 2
        yield positive, negative
        yield negative, positive


def compatible(a, b, circuits):
    return all(not (p <= a and q <= b) for p, q in circuits)


def check_tiling(cells, volume, circuits):
    return (all(compatible(a, b, circuits) for a, b in combinations(cells, 2))
            and sum(abs(det(sorted(c))) for c in cells) == volume)


def is_path(cells):
    return len(cells) == len(set(cells)) and all(len(a & b) == 3 for a,b in zip(cells, cells[1:]))


def completions(frozen, labels, vol, circuits):
    available = []
    for four in combinations(labels, 4):
        candidate = frozenset(four)
        if candidate not in frozen and all(compatible(candidate, f, circuits) for f in frozen):
            available.append(candidate)
    survivors = []
    for length in range(len(available)+1):
        for extra in combinations(available, length):
            cells = frozen + list(extra)
            if check_tiling(cells, vol, circuits):
                survivors.append(cells)
    return available, survivors


def has_path(cells):
    def extend(last, remaining):
        return not remaining or any(len(last & s) == 3 and extend(s, remaining-{s})
                                    for s in remaining)
    return any(extend(s, set(cells)-{s}) for s in cells)


def verify():
    labels = sorted(POINTS)
    assert all(det(t) != 0 for t in combinations(labels, 4))
    old_labels = [v for v in labels if v != 'x']
    old_boundary, old_vol = hull(old_labels)
    boundary, vol = hull(labels)
    assert set.union(*map(set, old_boundary)) == set(old_labels)
    assert set.union(*map(set, boundary)) == set(labels)
    assert old_boundary - boundary == set(map(frozenset, ("abc","acd")))
    assert set.union(*(set(f)-{'x'} for f in boundary if 'x' in f)) == set("abcd")
    circuits = list(parts(labels))
    old = list(map(frozenset, OLD_PATH))
    repaired = list(map(frozenset, REPAIRED_PATH))
    assert check_tiling(old, old_vol, circuits) and is_path(old)
    assert check_tiling(repaired, vol, circuits) and is_path(repaired)

    frozen = list(map(frozenset, FROZEN))
    available, survivors = completions(frozen, labels, vol, circuits)
    names = sorted("".join(sorted(t)) for t in available)
    print(f"Normalized hull volumes: {old_vol} before, {vol} after")
    print("Compatible additional tetrahedra:", ", ".join(names))
    assert len(available) == 7 and len(survivors) == 2
    for cells in survivors:
        neighbors = {t:{s for s in cells if len(t & s) == 3} for t in cells}
        h, middle, k = frozen
        left, cap = map(frozenset, ("abcp","abcx"))
        assert neighbors[h] == {left} and len(neighbors[k]) == 1
        assert left in neighbors[middle] and len(neighbors[middle]) == 2
        assert left in neighbors[cap] and len(neighbors[cap]) == 2
        extra = sorted("".join(sorted(t)) for t in set(cells)-set(frozen))
        print("Completion beyond frozen:", ", ".join(extra))
    print("Old cell allowed to change; eligible additional cells; completions; traceable")
    for remove in [None]+old:
        fixed = [t for t in old if t != remove]
        eligible, full = completions(fixed, labels, vol, circuits)
        successful = sum(has_path(cells) for cells in full)
        assert not successful
        print("".join(sorted(remove)) if remove else "none", len(eligible), len(full), successful)
    assert len(set(old)-set(repaired)) == 2
    assert sum(t not in repaired for t in frozen) == 1
    print("Repaired path:", " ".join(REPAIRED_PATH))


if __name__ == "__main__":
    verify()
