"""Rational interval certificates for a collinear pair of disks in a disk.

This module is independent of NumPy and the floating-point spectral solver.
The physical normalization is a drive sum c_n cos(n theta) divided by
sqrt(pi sum c_n^2). A weighted Taylor majorant encloses every omitted mode.
See paper/certificate.tex for the proof.
"""

from fractions import Fraction as F
from math import comb

from .core import Box, Experiment, Instrument, number
from .networks import solve


def power_average(weights):
    if not weights or min(weights) < 1 or any(type(l) is not int for l in weights):
        raise ValueError("harmonic indices start at 1")
    w = {l: number(c) for l, c in weights.items()}
    if not any(w.values()):
        raise ValueError("zero drive")
    return w, sum(c * c for c in w.values())


def centered_loss(weights, radius_sq, p):
    """Closed form diagonal Neumann to Dirichlet power loss."""
    w, norm = power_average(weights)
    p, radius_sq = number(p), number(radius_sq)
    if not 0 < p < 1 or not 0 < radius_sq < 1:
        raise ValueError("positive contrast and an interior circle required")
    return (
        sum(2 * p * radius_sq**l * c * c / (l * (1 + p * radius_sq**l)) for l, c in w.items())
        / norm
    )


def _image(x, y, a, l, m):
    # [w^m] (a (x+a w)/(1-y (x+a w)))^l
    return sum(
        a**l
        * comb(l, j)
        * x ** (l - j)
        * a**j
        * comb(l + m - j - 1, m - j)
        * (y * a) ** (m - j)
        / (1 - y * x) ** (l + m - j)
        for j in range(min(l, m) + 1)
    )


def pair_interval(weights, a, h, p, order=5, rho=5, sine=False):
    """Power of cosine or sine weights on equal disks at ±h, p=q/(2+q)."""
    a, h, p, rho = map(number, (a, h, p, rho))
    w, norm = power_average(weights)
    if (
        not (0 < a < h and h + a < 1 and 0 < p < 1 and rho > 1)
        or rho * a >= 2 * h
        or h * (h + rho * a) >= 1
        or order < 1
    ):
        raise ValueError("invalid geometry or Taylor majorant radius")
    # Infinity over disks of the l1 norm on each Laurent sequence.
    mutual = a / (2 * h - a)
    image = a * (h + a) / (1 - h * (h + a))
    contraction = p * (mutual + 2 * image)
    if contraction >= 1:
        raise ValueError("majorant does not contract")
    ix = [(x, m) for x in (-h, h) for m in range(1, order + 1)]
    mat, rhs = [], []
    for x, m in ix:
        rhs.append(
            -p * sum(c * comb(l, m) * x ** (l - m) * a**m / l for l, c in w.items() if l >= m)
        )
        row = []
        for y, l in ix:
            cross = (
                F(0) if x == y else (a / (x - y)) ** l * comb(l + m - 1, m) * (-a / (x - y)) ** m
            )
            if sine:
                cross = -cross
            row.append(F(int((x, m) == (y, l))) + p * (cross + _image(x, y, a, l, m)))
        mat.append(row)
    b = solve(mat, rhs)
    if not all(sum(t * u for t, u in zip(row, b)) == v for row, v in zip(mat, rhs)):
        raise ArithmeticError("rational solution did not satisfy all reflection equations")
    # Uniform tail bound after solving the first M equations exactly.
    m_rho = a / (2 * h - rho * a)
    i_rho = a * (h + rho * a) / (1 - h * (h + rho * a))
    drive_rho = sum(abs(c) * (h + rho * a) ** l / l for l, c in w.items() if l > order)
    tails = [
        p
        * (
            drive_rho
            + sum(abs(v) * (i_rho**l + (m_rho**l if x != y else 0)) for (y, l), v in zip(ix, b))
        )
        / rho ** (order + 1)
        for x in (-h, h)
    ]
    error = max(tails) / (1 - contraction)

    def readout(y, l):
        return (
            -2
            * sum(c * comb(n - 1, l - 1) * a**l * y ** (n - l) for n, c in w.items() if n >= l)
            / norm
        )

    mid = sum(v * readout(*key) for key, v in zip(ix, b))
    # The functional depends only on the first max(w) coefficients.
    rad = error * sum(max(abs(readout(y, l)) for l in range(1, max(w) + 1)) for y in (-h, h))
    return (
        mid,
        rad,
        {
            "contraction": contraction,
            "coefficient_error": error,
            "majorant_radius": rho,
            "order": order,
        },
    )


def separation_lab(order=5):
    """An exact noisy interrogation. The two cheaper channel choices overlap."""
    a, h, p, noise = F(1, 200), F(1, 25), F(1, 2), F(6, 10**8)
    details, menu = {}, []
    for name, cost, drive in (
        ("dipole", 1, {1: 1}),
        ("quadrupole", 1, {2: 1}),
        ("mixed", 2, {1: 7, 3: 4}),
    ):
        one = centered_loss(drive, 2 * a * a, p)
        two, error, cert = pair_interval(drive, a, h, p, order=order)
        menu.append(
            Experiment(
                name, cost, {"one": Box.around(one, noise), "two": Box.around(two, noise + error)}
            )
        )
        d = abs(two - one)
        details[name] = {
            **cert,
            "one": one,
            "two_mid": two,
            "two_error": error,
            "gap_lo": max(F(0), d - error),
            "gap_hi": d + error,
            "twice_noise": 2 * noise,
            "weights": drive,
        }
    return Instrument({"one": "one", "two": "two"}, menu), details
