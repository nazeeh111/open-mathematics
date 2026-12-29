"""A twelve-ticket example, using exact integer counts with replacement."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

TICKETS = ((0, 5), (3, 4), (4, 2), (16, 1))
N = 12


def expect_formula(m):
    """Numerator of the expected top-two sum over the common denominator."""
    def hits(r):
        return 2*N**m - 2*(N-r)**m - m*r*(N-r)**(m-1)
    return 3*hits(7) + hits(3) + 12*hits(1)


def enumerate_counts(m):
    """A second prophet calculation, by numbers of each ticket value."""
    total = 0
    for t in range(m+1):
        for s in range(m+1-t):
            for u in range(m+1-t-s):
                z = m-t-s-u
                ways = (comb(m,t)*comb(m-t,s)*comb(m-t-s,u) * 2**s * 4**u * 5**z)
                paid = 16*min(t,2) + 4*min(s,max(2-t,0)) + 3*min(u,max(2-t-s,0))
                total += ways*paid
    return total


@lru_cache(None)
def value(m, k):
    if not m or not k:
        return 0
    return sum(w*max(value(m-1,k), p*N**(m-1)+value(m-1,k-1)) for p, w in TICKETS)


def second(m):
    # Use the best of the five nested acceptance regions.
    future = [Q(0)]*3
    for _ in range(m):
        old = future[:]
        for j in (1, 2):
            future[j] = max(sum(w*((p+old[j-1]) if i >= t else old[j])
                                for i,(p,w) in enumerate(TICKETS))/N for t in range(5))
    return future[2]


def four_draws():
    # Rows indexed by open slots and passes left.
    cutoffs = {(1, 2): Q(3,20), (1, 1): Q(5,16),
               (2, 2): Q(12,25), (2, 1): Q(5,8)}
    def count(q, j, b):
        if j == 0:
            return Q(0)
        if b == 0:
            return j*q
        t = cutoffs[j,b]
        return min(t,q) + t*count(q,j-1,b) + (1-t)*count(q,j,b-1)

    knots = [Q(0), *sorted(cutoffs.values()), Q(1)]
    for i,t in enumerate(map(Q, ("0", "0.23", "0.39", "0.575", "0.676"))):
        def gap(q):
            tangent = 4*t-4*t**3+2*t**4+(q-t)*(4-12*t*t+8*t**3)
            return count(q,2,2)-Q(906,1000)*tangent
        left, right = (gap(q) for q in knots[i:i+2])
        if min(left,right)<0:
            raise ArithmeticError(("tangent", i))
        print("Piece",i+1,"endpoint floors in millionths",int(10**6*left),int(10**6*right))

    # Upper bound. Compare Bellman recursion with full hindsight for
    # this law, enumerating the ordered tuples of the six possible values.
    from itertools import product
    from math import prod
    mass = ((0,65),(62,20),(91,37),(100,32),(138,45),(5993,1))
    if sum(a for _,a in mass) != 200:
        raise ArithmeticError("law size")
    V = [0,0,0]
    for i in range(4):
        V = [0] + [sum(w*max(V[j-1]+x*200**i,V[j]) for x,w in mass) for j in (1,2)]
    P = sum(sum(sorted(v for v,_ in t)[-2:])*prod(w for _,w in t)
            for t in product(mass,repeat=4))
    print("Upper law, both numerators over 200^4", V[2], P)
    if not 906*P <= 1000*V[2] < 907*P:
        raise ArithmeticError("upper bound")

def check():
    four_draws()
    ratios = {}
    for m in range(2,41):
        a, b = value(m,2), expect_formula(m)
        if Q(a,N**m) != second(m) or b != enumerate_counts(m):
            raise ArithmeticError(("expectations",m))
        ratios[m] = Q(a,b)
        if m <= 10 or m == 40:
            print(m, a, b, 10**6*a//b)
    if any((x >= Q(904,1000) if 5 <= m <= 9 else x <= Q(907,1000))
           for m,x in ratios.items()):
        raise ArithmeticError("location")
    if any(x <= ratios[7] for m,x in ratios.items() if m != 7):
        raise ArithmeticError("minimum")
    if 1000*value(40,2) <= 907*32*N**40:
        raise ArithmeticError("continuation")
    print("The ratios below 0.904 occur exactly at horizons 5 through 9.")
    print("All other ratios exceed 0.907. The unique minimum is at 7.")


if __name__ == "__main__":
    check()
