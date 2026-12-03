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
