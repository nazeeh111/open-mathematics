"""Check the sign-twisted parallel constraints of a two-sheeted pentagon lift."""

from itertools import combinations


def determinant(matrix, prime):
    rows = [row[:] for row in matrix]
    product = 1
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col] % prime), None)
        if pivot is None:
            return 0
        if pivot != col:
            rows[pivot], rows[col] = rows[col], rows[pivot]
            product = -product
        value = rows[col][col] % prime
        product = product * value % prime
        for i in range(col + 1, len(rows)):
            factor = rows[i][col] * pow(value, -1, prime) % prime
            for j in range(col, len(rows)):
                rows[i][j] = (rows[i][j] - factor * rows[col][j]) % prime
    return product % prime


def main():
    prime = 11
    zeta = 3
    assert pow(zeta, 5, prime) == 1 and zeta != 1
    points = [(pow(zeta, i, prime), pow(zeta, -i, prime)) for i in range(5)]
    rows = []
    for i, j in combinations(range(5), 2):
        x, y = points[i]
        u, v = points[j]
        normal = (v - y, x - u)
        sign = -1 if {i, j} <= {1, 2, 3} else 1
        row = [0] * 10
        row[2*i:2*i+2] = normal
        row[2*j:2*j+2] = [-sign * entry for entry in normal]
        rows.append(row)
    residue = determinant(rows, prime)
    assert residue == 2
    print("Signed direction matrix determinant modulo 11 =", residue)


if __name__ == "__main__":
    main()
