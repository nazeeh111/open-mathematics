"""Replay failures of proposed converse arguments on folded orders.

All indices are column indices, starting at zero. A straight step is
identified by its initial column. Run with assertions enabled.
"""
from flat import fold
from shortcuts import Path

FIRST = (
    (6, 3, 44, 19, 20, 35, 36, 43, 4, 5, 42, 37, 34, 21,
     24, 31, 12, 51, 52, 53, 50, 13, 30, 25, 18, 45, 2, 7),
    (9, 0, 47, 16, 27, 28, 15, 48, 55, 10, 41, 38, 33, 22,
     23, 32, 39, 40, 11, 54, 49, 14, 29, 26, 17, 46, 1, 8),
)
SECOND = (
    (3, 4, 57, 42, 17, 18, 33, 34, 41, 58, 59, 40, 35, 32,
     19, 22, 29, 10, 49, 50, 51, 48, 11, 28, 23, 16, 43, 56, 5, 2),
    (0, 7, 54, 45, 14, 25, 26, 13, 46, 53, 8, 39, 36, 31,
     20, 21, 30, 37, 38, 9, 52, 47, 12, 27, 24, 15, 44, 55, 6, 1),
)
ROOT = (
    (0, 53, 38, 13, 14, 29, 30, 37, 54, 55, 36, 31, 28, 15,
     18, 25, 6, 45, 46, 47, 44, 7, 24, 19, 12, 39, 52, 1),
    (3, 50, 41, 10, 21, 22, 9, 42, 49, 4, 35, 32, 27, 16,
     17, 26, 33, 34, 5, 48, 43, 8, 23, 20, 11, 40, 51, 2),
)


def pairs(path, cut):
    """Pair consecutive contacts, reading cyclically from the chosen column."""
    result = []
    for p in path.charge:
        if path.direction[p] < 0:
            continue
        below = path.desc[p]
        children = below.difference(*(path.desc[i] for i in below))
        group = [p] + [i for i in children if path.direction[i] < 0]
        group.sort(key=lambda k: (k < cut, k))
        assert len(group) % 2 == 0
        partner = group[group.index(p) ^ 1]
        result.append(tuple(sorted((p, partner))))
    return result


def interior(path, i, j):
    return sum(e for k, e in path.charge.items() if i < k < j)


def support(path, chords):
    """Check the full list of conditions in the mixed matching theorem."""
    positive = {i for i in path.charge if path.direction[i] > 0}
    used = set()
    for i, j in chords:
        assert i < j and i not in used and j not in used
        assert path.direction[i] != path.direction[j]
        assert path.height[j] - path.height[i] == 1
        assert path.charge[i] == -path.charge[j] and interior(path, i, j) == 0
        assert all((i < x < j) == (i < y < j) for x, y in chords)
        used.update((i, j))
    assert positive <= used


def check_reconnection():
    """A valid pair can leave a crossing when the middle columns are removed."""
    from cancellation import check_weave
    from shortcuts import alternates, physical

    rows = [[19, 10, 7, 4, 13, 14, 3, 8, 9, 0],
            [18, 11, 6, 5, 12, 15, 2, 1, 16, 17]]
    path = Path(rows, -1)
    assert path.bits == "1101111101010110101010011001"
    assert path.compass == "SNSSNNWNW"
    path.check_active()
    assert path.desc[7] == {1, 3, 5}
    assert check_weave(path, [(5, 7)]) == [0, 1, 2, 3, 4]
    shortened = [row[:6] + row[8:] for row in rows]
    top = shortened[0]
    assert alternates((top[1], top[2]), (top[5], top[6]))
    assert not physical(shortened)
    assert fold(path.compass)
    print("Width 10 admits the pair (5, 7). Deleting columns 6 and 7 creates a crossing.")


def replay():
    check_reconnection()
    for offset, rows in enumerate((FIRST, SECOND)):
        path = Path(rows, 1)
        path.check_core()
        assert fold(path.compass)
        cut = min(range(1, path.n-1), key=lambda k: path.intervals[k][0])
        i, j = 16 + offset, 20 + offset
        assert cut == 1 and (i, j) in pairs(path, cut)
        assert (path.height[i], path.height[j]) == (2, 1)
        assert interior(path, i, j) == -2
        good = pairs(path, 7 + offset)
        support(path, good)
        print(f"Width {path.n} fails at ({i}, {j}) and admits {good}")
    path = Path(ROOT, 1)
    path.check_core()
    assert fold(path.compass)
    assert 7 in path.charge and path.direction[7] == -1 and path.height[7] == -1
    assert all(7 not in children for children in path.desc.values())
    assert [(i, j) for i, j, _, _ in path.shortcuts()] == [(1, 25), (12, 14)]
    print("Width 28 has a negative root at step 7 of height -1")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
