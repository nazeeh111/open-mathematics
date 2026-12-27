"""Check how the two negative-start walks join at the lowest column."""
from flat import outlines
from shortcuts import Path
from samples import EXAMPLES


def walk(rows):
    path = Path(rows, -1)
    out = "".join(
        ("N" if path.charge[i] * path.direction[i] > 0 else "S")
        if i in path.charge else
        ("C" if path.height[i+1] > path.height[i] else "R")
        for i in range(path.n-1)
    )
    return out + "R" + out[::-1].translate(str.maketrans("CR", "RC"))


def check(rows):
    path = Path(rows, 1)
    k = min(range(path.n), key=path.intervals.__getitem__)
    left = walk([row[k::-1] for row in rows])
    right = walk([row[k:] for row in rows])
    # The two negative starts lie on different copies of the boundary.
    if path.direction[k] == 1:
        word = left + right[::-1]
        start = 2*path.n-k
    else:
        word = right + left[::-1]
        start = k+1
    boundary = "R" + next(outlines(path.compass))[2:]
    assert word == boundary[start:] + boundary[:start], (path.compass, k, word, boundary)
    return word


if __name__ == "__main__":
    from counterexamples import FIRST, SECOND, ROOT
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert check([[0], [1]]) == "RR"
    assert check([[4, 3, 5, 0, 9], [1, 2, 6, 7, 8]]) == "RNRRCNCSRS"
    for label, _, rows in EXAMPLES:
        check(rows)
    for rows in (FIRST, SECOND, ROOT):
        check(rows)
    print("Oriented walks agree with the doubled boundary in", len(EXAMPLES)+5, "orders.")
