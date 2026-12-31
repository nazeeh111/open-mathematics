"""Verify the direction certificates and the finite quotient bound. No floats."""
from itertools import product
import json

TABLE = ("43402434121", "32010343012", "20143420134", "01034302343",
         "12420143432", "34301034321", "43010243202", "32104301034",
         "20243212143", "02434101431", "14321013212")
ROWS = ((0, 0, 2, 2), (0, 2, 4, 4), (1, 1, 7, 7), (1, 3, 8, 2),
        (2, 5, 4, 10), (0, 1, 2, 5), (0, 4, 3, 10), (0, 1, 5, 6),
        (1, 4, 6, 2), (0, 1, 2, 1))


def check(condition):
    if not condition:
        raise ArithmeticError("residue test failed")


def blocks():
    out = {r: [] for r in range(1, 11)}
    for x, y in product(range(11), repeat=2):
        r = (x*x + y*y) % 11
        if r:
            k = pow(r, -1, 11)
            out[r].append((x, y, x*k % 11, y*k % 11))
    check(all(len(v) == 12 for v in out.values()))
    return out


def project(coeff, word):
    return sum(a*b for a, b in zip(coeff, word)) % 11


def numer(t, scale):
    # scale^5 * P(t / scale), P the minimal polynomial used in the text
    return (t**5 + t**4*scale - 4*t**3*scale**2 - 3*t**2*scale**3
            + 3*t*scale**4 + scale**5)


def verify():
    dirs = blocks()
    check(len(TABLE) == 11 and all(len(s) == 11 and set(s) <= set("01234") for s in TABLE))
    for x, y in product(range(11), repeat=2):
        for i, j, _, _ in dirs[1]:
            check(TABLE[y][x] != TABLE[(y+j) % 11][(x+i) % 11])
    for h, coeff in enumerate(ROWS, 1):
        for j in range(4):
            for edge in dirs[pow(h, j, 11)]:
                delta = project(coeff, edge)
                for start in range(11):
                    check(start // 2 != ((start + delta) % 11) // 2)

    scale = 10000
    lo = [2*scale, 16825, 8308, -2847, -13098, -19190]
    for j in range(1, 6):
        check(lo[j]+1 < lo[j-1])
        check(numer(lo[j], scale)*numer(lo[j]+1, scale) < 0)
    best = 121*scale
    witnesses = {}
    for a, b, c, d in product(range(11), repeat=4):
        ok = 0
        total = 0
        for r, offsets in dirs.items():
            accept = True
            for x, y, s, t in offsets:
                k = (a*x+b*y+c*s+d*t) % 11
                total += lo[min(k, 11-k)]
                if k in (0, 1, 10):
                    accept = False
            if accept:
                ok |= 1 << (r-1)
        best = min(best, total)
        witnesses.setdefault(ok, [a, b, c, d])
    # Sum over both signs, so the spectral denominator is twice scale.
    check(best > -20 * (2*scale))
    counts = [0]*11
    for subset in range(1, 1024):
        if any(subset & w == subset for w in witnesses):
            counts[subset.bit_count()] += 1
    check(counts == [0, 10, 45, 120, 70, 0, 0, 0, 0, 0, 0])
    return dict(linear_forms=11**4, covered=counts, rotations=len(ROWS),
                offsets=sum(map(len, dirs.values())),
                spectral_numerator=best, spectral_denominator=2*scale,
                quotient_lower_bound=8, plane_lower_bound_from_this_check=None)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
