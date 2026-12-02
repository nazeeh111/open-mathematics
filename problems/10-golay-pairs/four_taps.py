"""Possible odd primes for a four-term reciprocal filter, with no degree bound."""
from itertools import product
from low_degree import I, ONE, LETTERS, add, divide, integer_lift, multiply, prime_factors, scale

# Covers all relative delay coincidences after reversal. The actual integer
# distances do not matter to the local residual test.
TYPES = {"left": (9, 1, 3), "right": (9, 1, 6),
         "center": (8, 1, 4), "reflected": (8, 1, 7)}


def lifts(kind):
    if kind == "reflected":
        result = set()
        for delta, tau in product((-2,0,2), repeat=2):
            for x,y in LETTERS:
                c = divide((-delta, tau-delta*x), (2,x-y))
                b = multiply(I, add(c, (delta,0)))
                if c != (0,0) and b != (0,0):
                    result.add((ONE,c,b,I))
        return result
    result = set()
    for c in (-2,2):
        for a,b in LETTERS:
            for old in (-1,1):
                val = a-b-c*old
                if not val:
                    continue
                if kind == "left":
                    h = (val,0)
                elif kind == "right":
                    h = (0,-val)
                else:
                    h = (val//2,-val//2)
                result.add((ONE,(c,0),h,I))
    return result


def local_primes(kind):
    d,r,s = TYPES[kind]
    primes = set()
    largest = 0
    for lift in lifts(kind):
        scale_factor, coefficients = integer_lift(lift)
        assert scale_factor in (1,2)
        w = dict(zip((0,r,s,d),coefficients))
        values = {(0,0)}
        for k in sorted(set(w) | {d-i for i in w}):
            terms = {add(scale(w.get(d-k,(0,0)),a),
                         scale(multiply((0,1),w.get(k,(0,0))),-b))
                     for a,b in ((0,0),*LETTERS)}
            values = {add(t,u) for t in values for u in terms}
        for x,y in values:
            while (x or y) and x%2 == y%2 == 0:
                x,y=x//2,y//2
            norm = x*x+y*y
            largest = max(norm,largest)
            if norm:
                primes.update(p for p in prime_factors(norm) if p%4 == 1)
    return len(lifts(kind)), largest, sorted(primes)


if __name__ == "__main__":
    for shape in TYPES:
        print(shape,*local_primes(shape))
