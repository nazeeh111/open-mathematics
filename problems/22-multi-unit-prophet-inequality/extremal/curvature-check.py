"""Exact finite checks of the layer curvature and centered summation identities."""
from fractions import Fraction as Q
from math import comb


def point(t, i, q):
    return comb(t,i)*q**i*(1-q)**(t-i) if 0 <= i <= t else 0


def main():
    for k in (1,2,4):
        for q in (Q(1,17), Q(2,5), Q(1)):
            values = [sum(min(k,i)*point(t,i,q) for i in range(t+1))
                      for t in range(24)]
            def second(t):
                return values[t+1]-2*values[t]+values[t-1]
            for t in range(1,22):
                assert second(t) == -q**2*point(t-1,k-1,q)
                assert second(t+1)-second(t) == q**3*(point(t-1,k-1,q)-point(t-1,k-2,q))
            for h in range(1,11):
                total = sum((h-abs(i))*second(12+i) for i in range(1-h,h))
                assert total == values[12+h]+values[12-h]-2*values[12]
    print("Capped-binomial curvature and centered summation checks passed.")


if __name__ == "__main__":
    if not __debug__: raise SystemExit("Run without -O.")
    main()
