"""Quadratic phase screen for four Bell-pair encoding."""
from itertools import product
from sys import argv
from random import Random

from candidate import CUTS


def code(u, p):
    ax, az, bx, bz = u
    # In both fields eta squared has constant coefficient -1.
    omega_linear = 1 if p == 2 else 0
    return ((ax, az), (bx, bz), ((ax+bx) % p, (az+bz) % p),
            ((ax-bz) % p, (az+bx+omega_linear*bz) % p))


def affine_spaces(p):
    units = list(product(range(p), repeat=4))
    return [tuple(u for u in units if code(u,p)[site] == (0,0)) for site in range(4)]


def basis(space, p):
    vectors = []
    span = {(0,)*4}
    for u in space:
        if u not in span:
            vectors.append(u)
            span = {tuple((x+a*y) % p for x,y in zip(v,u)) for v in span for a in range(p)}
    return vectors


def full_rank(mat, p):
    m = [list(row) for row in mat]
    for i in range(len(m)):
        j = next((j for j in range(i,len(m)) if m[j][i] % p), None)
        if j is None:
            return False
        m[i],m[j] = m[j],m[i]
        for j in range(i+1,len(m)):
            m[j] = [(a*m[i][i]-b*m[j][i]) % p for a,b in zip(m[j],m[i])]
    return True


def cut_data(p):
    kernels = [basis(space,p) for space in affine_spaces(p)]
    whole = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    for left, _ in CUTS:
        intact_left = [j for j in range(4) if all(k in left for k in (2*j,2*j+1))]
        intact_right = [j for j in range(4) if all(k not in left for k in (2*j,2*j+1))]
        if len(intact_left) == 2:
            yield ()
            continue
        old = kernels[intact_left[0]] if intact_left else whole
        delta = kernels[intact_right[0]] if intact_right else whole
        split = [j for j in range(4) if j not in intact_left + intact_right]
        yield tuple(tuple((c,d,sum(
            -code(d,p)[j][1]*code(c,p)[j][0] if 2*j in left else
            -code(d,p)[j][0]*code(c,p)[j][1] for j in split))
            for d in delta) for c in old)


UPPER = [(i,j) for i in range(4) for j in range(i,4)]


def score(weights, data, p):
    def bilinear(c,d):
        return sum(w*(c[i]*d[j]+(0 if i==j else c[j]*d[i]))
                   for w,(i,j) in zip(weights,UPPER))
    return tuple(not mat or full_rank([[bilinear(c,d)+w for c,d,w in row]
                                      for row in mat],p) for mat in data)


def main():
    dat2,dat3 = cut_data(2),cut_data(3)
    dat2,dat3 = tuple(dat2),tuple(dat3)
    best2 = max((sum(profile), w, profile)
                for w in product(range(2),repeat=10) for profile in [score(w,dat2,2)])
    print("Binary maximum", best2, flush=True)
    random = Random(25)
    best = (0,0)
    for _ in range(3000):
        w = tuple(random.randrange(3) for _ in UPPER)
        profile = score(w,dat3,3)
        common = sum(a and b for a,b in zip(best2[2],profile))
        ranks = (common,sum(profile))
        if ranks > best:
            best = ranks
            print("Product score / ternary score", best, "ternary weights", w, flush=True)
        if common == best2[0]:
            break


def add(c, d, p):
    return tuple((x+y) % p for x,y in zip(c,d))


def quadratic_character(weights, c, d):
    return sum(w*(c[i]*d[j]+(0 if i==j else c[j]*d[i]))
               for w,(i,j) in zip(weights,UPPER))


BINARY_PHASE = (1, 1, 1, 1, 1, 1, 0, 1, 1, 0)
TERNARY_PHASE = (0, 0, 1, 0, 0, 1, 0, 2, 2, 2)


def mixed_cut(left, selector, index):
    """Exact test for omega^(c2[selector] * c3[index]^2)."""
    intact_left = [j for j in range(4) if all(k in left for k in (2*j,2*j+1))]
    intact_right = [j for j in range(4) if all(k not in left for k in (2*j,2*j+1))]
    if len(intact_left) == 2:
        return True
    split = [j for j in range(4) if j not in intact_left + intact_right]
    spaces = []
    for p,w in ((2,BINARY_PHASE),(3,TERNARY_PHASE)):
        fibres = {}
        deltas = []
        for c in product(range(p),repeat=4):
            labels = code(c,p)
            fibres.setdefault(labels[intact_left[0]] if intact_left else None,[]).append(c)
            if not intact_right or labels[intact_right[0]] == (0,0):
                deltas.append(c)
        rows = []
        for d in deltas:
            delta_code = code(d,p)
            row = []
            for fibre in fibres.values():
                entries = []
                for c in fibre:
                    labels = code(c,p)
                    exponent = (quadratic_character(w,c,d) + sum(
                        -delta_code[j][1]*labels[j][0] if 2*j in left else
                        -delta_code[j][0]*labels[j][1] for j in split)) % p
                    entries.append((c,add(c,d,p),exponent))
                row.append(entries)
            rows.append((d,row))
        spaces.append(rows)
    for d2, rows2 in spaces[0]:
        for d3, rows3 in spaces[1]:
            if not any(d2) and not any(d3):
                continue
            for row2 in rows2:
                for row3 in rows3:
                    total = [0,0,0]
                    for c2,e2,sign in row2:
                        for c3,e3,phase in row3:
                            exponent = (phase + e2[selector]*e3[index]**2
                                        - c2[selector]*c3[index]**2) % 3
                            total[exponent] += 1-2*sign
                    if len(set(total)) != 1:
                        return False
    return True


def mixed_screen():
    for selector,index in product(range(4),repeat=2):
        count = sum(mixed_cut(left,selector,index) for left,_ in CUTS)
        print("Mixed square selector", selector, index, count, flush=True)


if __name__ == "__main__":
    if "--mixed" in argv:
        mixed_screen()
    else:
        main()
