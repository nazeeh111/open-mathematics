"""Exact layer comparisons immediately below and above the sharp retention."""
from fractions import Fraction as Q
from math import comb


def count(t, k, q):
    return sum(min(j,k)*comb(t,j)*q**j*(1-q)**(t-j) for j in range(1,t+1))


for n, N, k in [(3, 4, 1), (7, 12, 2), (9, 17, 5)]:
    power = Q(comb(n-1,k),comb(N-1,k))
    lo, hi = Q(0), Q(1)
    for _ in range(20):
        mid = (lo+hi)/2
        if mid**k <= power:
            lo = mid
        else:
            hi = mid
    for q in (Q(1,100), Q(1,3), Q(3,4), Q(1)):
        assert n*count(N,k,lo*q) >= N*lo*count(n,k,q)
    q = Q(1,2**45)
    assert n*count(N,k,hi*q) < N*hi*count(n,k,q)
    print(f"Passed exact retention checks for k={k}, n={n}, N={N}.")
