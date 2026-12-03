"""Uniform Fourier-penalized least squares for a sign-valued membership oracle.

The objective is E[(f-p)^2] + 2*penalty*sum(abs(phat[S])), minimized
over all real polynomials p on the cube. Inputs are packed integer masks.
"""
from fractions import Fraction
from math import ceil
from random import Random

from coset_fourier import character, heavy_coset_coefficients


def _sign(value):
    if value not in (-1, 1):
        raise ValueError("expected sign labels -1 or +1")
    return int(value)


def exact_walsh(values):
    """Normalized signed Walsh coefficients of a power-of-two sign table."""
    coefficients = [_sign(v) for v in values]
    size = len(coefficients)
    if not size or size & (size-1):
        raise ValueError("the truth table must have positive power-of-two length")
    step = 1
    while step < size:
        for start in range(0, size, 2*step):
            for i in range(start, start+step):
                a, b = coefficients[i], coefficients[i+step]
                coefficients[i], coefficients[i+step] = a+b, a-b
        step *= 2
    return tuple(Fraction(v, size) for v in coefficients)


def soft_value(coefficients, penalty):
    """Compute the value from signed coefficients, including all above threshold."""
    penalty = Fraction(penalty)
    if penalty < 0:
        raise ValueError("negative penalty")
    return 1-sum(max(abs(c)-penalty, 0)**2 for c in coefficients)


def estimate_value(n, oracle, penalty, error, failure, rng=None, *, enumerate_small=True):
    """Estimate the objective to additive error with failure at most failure.

    Exact enumeration is used if cheaper in queries than the coefficient
    estimation pool. Set enumerate_small=False to exercise the sampled
    path explicitly. The prefix search has a deterministic work cap.
    """
    penalty, error, failure = map(Fraction, (penalty, error, failure))
    if n < 0 or penalty <= 0 or not 0 < error < 1 or not 0 < failure < 1:
        raise ValueError("require n >= 0, positive penalty and error/failure in (0,1)")
    if penalty >= 1:
        return Fraction(1)
    if rng is None:
        rng = Random()

    def label(point):
        return _sign(oracle(point))

    cap = int(4/penalty**2)
    tolerance = error/(4*cap)
    # Bit length upper-bounds ln(4*cap/failure) in this parameter range.
    count = ceil(2*ceil(4*cap/failure).bit_length()/tolerance**2)
    domain = 1 << n
    if enumerate_small and domain <= count:
        return soft_value(exact_walsh(label(x) for x in range(domain)), penalty)

    masks = heavy_coset_coefficients(n, label, 0, [1 << i for i in range(n)],
                                     penalty, failure/2, rng)
    if not masks:
        return Fraction(1)
    totals = [0]*len(masks)
    for _ in range(count):
        x = rng.getrandbits(n)
        sign = label(x)
        for i, mask in enumerate(masks):
            totals[i] += sign * character(x & mask)
    estimate = soft_value((Fraction(v,count) for v in totals), penalty)
    return max(Fraction(0), min(Fraction(1), estimate))
