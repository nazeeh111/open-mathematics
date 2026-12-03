"""Sound early decisions from exact low-degree crossing moments."""
from fractions import Fraction
from crossing_moments import CrossingMoments


def psd(matrix):
    """Exact symmetric elimination, including a zero diagonal pivot."""
    a = [[Fraction(v) for v in row] for row in matrix]
    while a:
        pivot = a[0][0]
        if pivot<0 or (not pivot and any(a[0][1:])):
            return False
        a = [[a[i][j]-(a[i][0]*a[0][j]/pivot if pivot else 0)
              for j in range(1,len(a))] for i in range(1,len(a))]
    return True


def decide_from_sums(mu,d):
    """True or False is certified; None means these tests are inconclusive."""
    zero = [[mu[i+j]-int(i==j==0) for j in range(d+1)] for i in range(d+1)]
    if not psd(zero):
        return False
    positive = [[mu[i+j+1]-mu[i+j] for j in range(d+1)] for i in range(d+1)]
    if not psd(positive):
        return True
    return None


def decide(n,labels):
    data = CrossingMoments(n,labels)
    mu = []
    for d in range(len(data.events)+1):
        while len(mu)<=2*d+1:
            mu.append(data.power(len(mu)))
        result = decide_from_sums(mu,d)
        if result is not None:
            return result
    raise AssertionError("the positive support annihilator must separate")


def _largest_admissible(total, matrix):
    """Largest integer t in [0,total] with matrix - t E00 PSD."""
    lo, hi = 0, total
    diagonal = matrix[0][0]
    while lo < hi:
        mid = (lo+hi+1)//2
        matrix[0][0] = diagonal-mid
        if psd(matrix):
            lo = mid
        else:
            hi = mid-1
    return lo


def count_interval(mu, d):
    """Certified integer interval containing the zero-score multiplicity."""
    total = mu[0]
    gram = [[mu[i+j] for j in range(d+1)] for i in range(d+1)]
    shifted = [[mu[i+j+1]-mu[i+j] for j in range(d+1)] for i in range(d+1)]
    shifted[0][0] += total
    upper = _largest_admissible(total, gram)
    lower = total-_largest_admissible(total, shifted)
    return lower, upper


def count_folds(n, labels):
    data = CrossingMoments(n, labels)
    mu = []
    for d in range(len(data.events)+1):
        while len(mu) <= 2*d+1:
            mu.append(data.power(len(mu)))
        lower, upper = count_interval(mu, d)
        if lower == upper:
            return lower
    raise AssertionError("the full support annihilator gives a singleton")
