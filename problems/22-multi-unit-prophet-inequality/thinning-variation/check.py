"""Exact checks of the equal-mean thinning loss."""

from fractions import Fraction as Q
from math import comb, isqrt


DISPLAY_SCALE = 10**9
ROOT_SCALE = 10**12
SAMPLES = ((7, 2), (8, 4), (12, 10), (12, 12), (32, 8), (32, 24))


def ceiling(value):
    return -(-value.numerator // value.denominator)


def square_root_upper(value):
    scaled = value.numerator * ROOT_SCALE**2
    root = isqrt(scaled // value.denominator)
    if root**2 * value.denominator < scaled:
        root += 1
    return Q(root, ROOT_SCALE)


def padded_difference(left, right):
    size = max(len(left), len(right))
    return [
        (left[j] if j < len(left) else 0) - (right[j] if j < len(right) else 0)
        for j in range(size)
    ]


def benchmark(n, k):
    """Monomial coefficients of the capped binomial mean."""
    result = [Q(0)] * (n + 1)
    for j in range(1, n + 1):
        for i in range(n - j + 1):
            result[j + i] += min(k, j) * comb(n, j) * comb(n - j, i) * (-1)**i
    return result


def integrated_loss(n, k):
    """Integrate the derivative after the substitution t=nqs/(n+1)."""
    N = n + 1
    m = n - k
    result = [Q(0)] * (N + 1)
    for i in range(m + 1):
        degree = k - 1 + i
        integral = sum(
            Q((-1)**j * comb(degree, j), N**j * (j + 1) * (j + 2))
            for j in range(degree + 1)
        )
        result[k + 1 + i] = Q(n, N) * comb(n - 1, k - 1) * (
            (-1)**i * comb(m, i) * integral
        )
    return result


def check_integral(n, k):
    short = benchmark(n, k)
    retention = Q(n, n + 1)
    thinned = [
        coefficient * retention**j
        for j, coefficient in enumerate(benchmark(n + 1, k))
    ]
    loss = integrated_loss(n, k)
    assert loss == padded_difference(short, thinned), (n, k)
    return short, loss


def mode_mass(n, k):
    p = Q(k, n)
    return comb(n, k) * p**k * (1 - p)**(n - k)


def check_modes(n, k):
    """Check the derivative factorizations for p·pmf and p²·pmf."""
    m = n - k
    for power in (1, 2):
        a = k - 1 + power
        poly = [0] * a + [(-1)**i * comb(m, i) for i in range(m + 1)]
        derivative = [j * coefficient for j, coefficient in enumerate(poly) if j]
        if m == 0:
            assert derivative == [0] * (a - 1) + [a]
        else:
            factor = [(-1)**i * comb(m - 1, i) for i in range(m)]
            factored = padded_difference(
                [a * value for value in factor], [0] + [(a + m) * value for value in factor]
            )
            assert derivative == [0] * (a - 1) + factored
        mode = Q(a, a + m)
        attained = comb(n - 1, k - 1) * mode**a * (1 - mode)**m
        expected = (
            Q(k, n) * mode_mass(n, k) if power == 1 else
            Q(k * (k + 1), n * (n + 1)) * mode_mass(n + 1, k + 1)
        )
        assert attained == expected


def mode_ceiling(n, k):
    c_lower = 1 - square_root_upper(Q(n - k, n * k)) / 2
    assert c_lower > 0
    return max(k * mode_mass(n, k), (k + 1) * mode_mass(n + 1, k + 1)) / (
        2 * c_lower * n**2
    )


def evaluate(coefficients, q):
    result = Q(0)
    for coefficient in reversed(coefficients):
        result = result * q + coefficient
    return result


def lower_witness(short, loss):
    """Find a rational witness by grid search and local interval reduction."""
    def ratio(q):
        return evaluate(loss, q) / evaluate(short, q)

    grid = 256
    index = max(range(1, grid + 1), key=lambda j: ratio(Q(j, grid)))
    left, right = Q(index - 1, grid), min(1, Q(index + 1, grid))
    for _ in range(18):
        a, b = (2 * left + right) / 3, (left + 2 * right) / 3
        if ratio(a) < ratio(b):
            left = a
        else:
            right = b
    candidates = [Q(index, grid), (left + right) / 2]
    q = max(candidates, key=ratio)
    return q, ratio(q)


def bernstein_coefficients(poly):
    degree = len(poly) - 1
    return [
        sum(poly[i] * Q(comb(j, i), comb(degree, i)) for i in range(j + 1))
        for j in range(degree + 1)
    ]


def split_half(coefficients):
    left, right = [coefficients[0]], [coefficients[-1]]
    while len(coefficients) > 1:
        coefficients = [(a + b) / 2 for a, b in zip(coefficients, coefficients[1:])]
        left.append(coefficients[0])
        right.append(coefficients[-1])
    return left, right[::-1]


def nonnegative_cover(coefficients, depth=0):
    if min(coefficients) >= 0:
        return 1
    assert min(coefficients[0], coefficients[-1]) >= 0, "negative endpoint"
    assert depth < 24, "Bernstein cover did not close"
    left, right = split_half(coefficients)
    return nonnegative_cover(left, depth + 1) + nonnegative_cover(right, depth + 1)


def certify_upper(short, loss, upper):
    # Divide the polynomial inequality by q and retain its limit at zero.
    slack = padded_difference([upper * coefficient for coefficient in short], loss)
    assert slack[0] == 0
    return nonnegative_cover(bernstein_coefficients(slack[1:]))


def display(units):
    return f"{units // DISPLAY_SCALE}.{units % DISPLAY_SCALE:09d}"


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    for n in range(1, 21):
        for k in range(1, n + 1):
            check_integral(n, k)
            check_modes(n, k)
    print("Checked derivative integrals and modes for every 1 ≤ k ≤ n ≤ 20.")
    for n, k in SAMPLES:
        short, loss = check_integral(n, k)
        check_modes(n, k)
        analytic = mode_ceiling(n, k)
        certify_upper(short, loss, analytic)
        q, lower = lower_witness(short, loss)
        upper_units = ceiling(lower * DISPLAY_SCALE) + 2
        upper = Q(upper_units, DISPLAY_SCALE)
        leaves = certify_upper(short, loss, upper)
        lower_units = lower * DISPLAY_SCALE // 1
        print(
            f"n={n:2d}, k={k:2d}: loss in [{display(lower_units)}, "
            f"{display(upper_units)}], mode ceiling "
            f"{display(ceiling(analytic * DISPLAY_SCALE))}, "
            f"witness q≈{display(q * DISPLAY_SCALE // 1)}, {leaves} intervals."
        )


if __name__ == "__main__":
    main()
