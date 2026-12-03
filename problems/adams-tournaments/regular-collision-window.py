"""Exact independent-state term for a matching with free walk endpoints."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def matchings(times):
    if not times:
        yield ()
        return
    for j in range(1,len(times)):
        for rest in matchings(times[1:j]+times[j+1:]):
            yield ((times[0],times[j]),)+rest


def multiply(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


if __name__ == "__main__":
    n = 7
    for steps in ({1,2,3},{1,2,4}):
        d = len(steps)
        adj = [[int((j-i)%n in steps) for j in range(n)] for i in range(n)]
        k = [[adj[i][j]-adj[j][i] for j in range(n)] for i in range(n)]
        powers = [[[int(i==j) for j in range(n)] for i in range(n)]]
        for _ in range(5):
            powers.append(multiply(powers[-1],adj))
        tested = 0
        for a,b in product(range(3),repeat=2):
            left, right = powers[a],powers[b]
            signed = multiply(multiply(list(zip(*left)),k),list(zip(*right)))
            endpoint = Fraction(sum(k[i][j]*powers[a+b][i][j]
                                    for i,j in product(range(n),repeat=2)),n*d**(a+b))
            for r in (1,2,3):
                for pairs in matchings(tuple(range(2*r))):
                    first = next(i for i,p in enumerate(pairs) if 0 in p)
                    last = next(i for i,p in enumerate(pairs) if 2*r-1 in p)
                    observed = sum(signed[s[first]][s[last]] for s in product(range(n),repeat=r))
                    assert Fraction(observed,n**r*d**(a+b)) == (endpoint if first==last else 0)
                    tested += 1
        print("steps",sorted(steps),"conditional means checked",tested)
    for interior in range(7):
        for r in range(1,2+interior//2):
            direct = sum(1 for times in combinations(range(interior),2*r-2)
                         for _ in matchings(times))
            assert direct == comb(interior,2*r-2)*factorial(2*r-2)//(2**(r-1)*factorial(r-1))
    print("interior matching counts checked through six available times")
