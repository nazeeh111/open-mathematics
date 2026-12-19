"""Extra controls for D=2, including an equal-start signed example at 20."""

from itertools import combinations
from linear import bits, index, reverse, signed_norm, test_binary


def normalized(bits):
    return bits >> index(bits)


def boolean_binomials():
    for centered in [False, True]:
        checked = passed = 0
        for d in range(1, 15):
            sums = [1 | (1 << d)] if not centered else [
                (1 << i) | (1 << j) for i,j in combinations(range(1,d), 2)]
            for p in sums:
                for q in range(1, 1 << d, 2):
                    if centered:
                        q |= 1 << d
                    r = p ^ q
                    checked += 1
                    if any(((q & (q >> k)).bit_count() + (r & (r >> k)).bit_count()) % 2
                           for k in range(1,d+1)):
                        continue
                    passed += 1
                    assert q == reverse(r,d) and p == reverse(p,d)
        assert (checked,passed) == ((1097724,1926) if centered else (16383,381))
        print("Boolean binomials, centered",centered,"tested",checked,"solutions",passed)


def signmask(x):
    return sum((v < 0) << j for j,v in enumerate(x))


def examples():
    x = [1,1,-1,1,1,1,1,1,-1,-1]
    y = [1,1,-1,-1,1,-1,1,-1,1,1]
    assert signed_norm(x,y)
    for width in (1,10):
        C, E = [0]*20, [0]*20
        for j in range(10):
            k = 2*width*(j//width) + j%width
            C[k], E[k+width] = x[j], y[j]
        X = [u+v for u,v in zip(C,E)]
        Y = [u-v for u,v in zip(C,E)]
        assert signed_norm(X,Y)
        q = normalized(bits([u-v for u,v in zip(C,E[::-1])]))
        r = normalized(bits([v+u for v,u in zip(E,C[::-1])]))
        L = q.bit_length()-1
        assert q == r and (q ^ reverse(r,L)).bit_count() == 2
        flipped, found = test_binary(signmask(X),signmask(Y),20)
        assert flipped and (2,False) in found
        print("Length 20, block width",width, "D0=2 at",
              [j for j in range(L+1) if ((q ^ reverse(r,L)) >> j) & 1],
              "with second support reflected, compression passes")


if __name__ == "__main__":
    examples()
    boolean_binomials()
    print("PASS")
