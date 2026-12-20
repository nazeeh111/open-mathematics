"""Affine coverage for a three by three array over the field with five elements."""

from itertools import product


def project(sizes):
    """Add each allowed multiple of one column to the reachable five-tuples."""
    reachable = {(0, 0, 0, 0, 0)}
    for number, allowed in enumerate(sizes):
        i, j = divmod(number, 3)
        # Three row totals and the first two column totals.
        col = [int(i == k) for k in range(3)] + [int(j == k) for k in range(2)]
        reachable = {
            tuple((a + t * b) % 5 for a, b in zip(s, col))
            for s in reachable
            for t in allowed
        }
    return len(reachable)


def coefficients():
    values = []
    for t in (0, 1, 4):
        total = 0
        for x, y, z, w in product(range(5), repeat=4):
            cells = (x, y, -x - y, z, w, -z - w, -x - z, -y - w, x + y + z + w)
            term = 1
            for j, v in enumerate(cells):
                term *= v ** (2 - (j == 0) - (j == t))
            total += term
        values.append(total % 5)
    if values != [3, 0, 1]:
        raise ArithmeticError(values)
    print("Coefficients", *values)


def verify():
    results = []
    for steps in product((1, 2), repeat=7):
        it = iter(steps)
        lists = []
        for position in range(9):
            if position in (0, 4):
                lists.append((0, 1, 2, 3))
            else:
                t = next(it)
                lists.append((0, t, 2 * t))
        actual = project(lists)
        if actual != 5**5:
            raise ArithmeticError((steps, actual))
        results.append(actual)
    print("Arrays", len(results), "targets per array", min(results))


if __name__ == "__main__":
    coefficients()
    verify()
