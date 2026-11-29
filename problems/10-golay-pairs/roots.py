"""A binary length-106 witness for the relaxation at every 32nd root of unity."""

N = 106
ROWS = (
    (-1, -1, 1, 1, -1, -3, 1, 3, -1, -1, 4, -4, 0, -4, 2, 0),
    (-7, -3, 1, 1, 3, 3, 3, 1, 3, 3, 0, -2, 2, 2, 0, 4),
)


ROWS32 = (
    (-4, 0, 0, 0, -4, -2, 0, 2, 2, 0, 3, -3, -1, -1, 1, -1,
      3, -1, 1, 1, 3, -1, 1, 1, -3, -1, 1, -1, 1, -3, 1, 1),
    (-4, 0, 0, 2, 2, 0, 2, 2, 2, 0, -1, -1, 1, 1, -1, 1,
     -3, -3, 1, -1, 1, 3, 1, -1, 1, 3, 1, -1, 1, 1, 1, 3),
)


def lift(sums):
    """Choose the positive signs first in each residue class."""
    m = len(sums)
    row = [-1]*N
    for r, total in enumerate(sums):
        positions = range(r, N, m)
        count = len(positions)
        if abs(total) > count or (count + total) % 2:
            raise ValueError("unattainable residue sum")
        for j in positions[:(count + total)//2]:
            row[j] = 1
        if sum(row[j] for j in positions) != total:
            raise ArithmeticError("incorrect lift")
    return row


def verify(rows):
    m = len(rows[0])
    actual = [lift(s) for s in rows]
    folded = [sum(s[i]*s[(i+k) % m] for s in rows for i in range(m))
              for k in range(m)]
    if folded != [2*N] + [0]*(m-1):
        raise ArithmeticError("folded correlation identity failed")
    lag_one = sum(x*y for s in actual for x,y in zip(s,s[1:]))
    print(f"modulus {m}, folded sums {folded}, lifted lag-one sum {lag_one}")


if __name__ == "__main__":
    for parent, child in zip(ROWS, ROWS32):
        if tuple(child[i] + child[i+16] for i in range(16)) != parent:
            raise ArithmeticError("modulus-32 witness must refine modulus 16")
    verify(ROWS)
    verify(ROWS32)
    # For a complementary pair its pointwise product changes sign under reversal.
    # Residues 16 and 25 are mirror classes, each containing three positions.
    a, b = ROWS32
    if ((N-1-16) % 32 != 25 or len(range(16, N, 32)) != 3
            or len(range(25, N, 32)) != 3
            or (a[16], b[16], a[25], b[25]) != (3, -3, -1, 3)):
        raise ArithmeticError("mirror-class obstruction failed")
    print("Residue 16 forces three disagreements. Mirror 25 permits one agreement.")
