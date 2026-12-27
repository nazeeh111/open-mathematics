"""Build and verify affine bases of witnesses in dense examples over F5."""

from check_dense import certificate, matrix, mul
from check_five import rank


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 5


def affine_basis(u, v, a, b):
    # In the slice v.x=h the constraints separate. At most two exclusions
    # remain on each input coordinate. The last two sets, of size at least
    # three each, suffice to meet the desired scalar product.
    n = len(a)
    assert n >= 2 and all(u) and all(v)

    def anchor(h):
        choices = [
            [t for t in range(5) if t != x and (t + h * r) % 5 != y]
            for x, y, r in zip(a, b, u)
        ]
        prefix = [row[0] for row in choices[:-2]]
        total = dot(prefix, v)
        for x in choices[-2]:
            for y in choices[-1]:
                if (total + v[-2] * x + v[-1] * y) % 5 == h:
                    return prefix + [x, y]
        raise AssertionError("The two final sets did not meet")

    # Choose h so that the first coordinate has only one exclusion.
    # Moving coordinate i and compensating at 0 then costs at most three
    # of the four nonzero step sizes. The last point changes the slice.
    h = (b[0] - a[0]) * pow(u[0], -1, 5) % 5
    x = anchor(h)
    points = [x]
    for i in range(1, n):
        for t in range(1, 5):
            z = x.copy()
            z[i] = (x[i] + t) % 5
            z[0] = (x[0] - t * v[i] * pow(v[0], -1, 5)) % 5
            if z[i] != a[i] and (z[i] + h * u[i]) % 5 != b[i] and z[0] != a[0]:
                points.append(z)
                break
        else:
            raise AssertionError("No step available")
    points.append(anchor((h + 1) % 5))
    return points


def run():
    for n in (2, 3, 15, 27, 28, 50, 101):
        u, v = certificate(n)
        A = matrix(u, v)
        assert all(all(row) for row in A) and rank(A) == n
        for j in range(6):
            a = [(j * i * i + j) % 5 for i in range(n)]
            b = [((i + 1) * j**2) % 5 for i in range(n)]
            if j == 5:
                a = [1] * n
                b = [3] * n
            points = affine_basis(u, v, a, b)
            assert len(points) == n + 1
            for x in points:
                y = mul(A, x)
                assert all(s != t for s, t in zip(x, a))
                assert all(s != t for s, t in zip(y, b))
            assert rank([[1, *x] for x in points]) == n + 1
            if n == 28 and j == 0:
                print("F5 dense n=28 homogeneous affine basis")
                for x in points:
                    print("".join(map(str, x)))
        print("dense order", n, "affine evaluation rank", n + 1, "offset pairs", 6)


if __name__ == "__main__":
    run()
