"""Fourier modes in the linearization at the 28-cut Bell phase tensor."""
from itertools import product
from bell_search import BINARY_PHASE, TERNARY_PHASE, cut_data, quadratic_character, score


def dot(u, v):
    return sum(x*y for x,y in zip(u,v))


def surviving_modes(p, weights, cuts):
    data = list(cut_data(p))
    modes = set(product(range(p), repeat=4))
    for cut in cuts:
        matrix = data[cut]
        if not matrix:
            continue
        fibre = [row[0][0] for row in matrix]
        directions = [d for _,d,_ in matrix[0]]
        inverse = {}
        for scalars in product(range(p), repeat=len(directions)):
            displacement = tuple(dot(scalars, coords) % p for coords in zip(*directions))
            frequency = tuple(sum(a*(quadratic_character(weights,c,d)+s)
                                  for a,(c,d,s) in zip(scalars,row)) % p
                              for row in matrix)
            inverse[frequency] = displacement
        assert len(inverse) == p**len(directions)
        modes = {k for k in modes if dot(k,inverse[tuple(-dot(k,c) % p for c in fibre)]) % p == 0}
    return sorted(modes)


if __name__ == '__main__':
    a = score(BINARY_PHASE, cut_data(2), 2)
    b = score(TERNARY_PHASE, cut_data(3), 3)
    good = [i for i in range(35) if a[i] and b[i]]
    print(len(good), 'common perfect cuts')
    for p,w in [(2,BINARY_PHASE),(3,TERNARY_PHASE)]:
        modes=surviving_modes(p,w,good)
        print(p,len(modes),modes)
    from collections import Counter
    histograms = {}
    for p,w in [(2,BINARY_PHASE),(3,TERNARY_PHASE)]:
        retained = [set(surviving_modes(p,w,[i])) for i in good]
        losses = {k:sum(k not in keep for keep in retained)
                  for k in product(range(p),repeat=4) if any(k)}
        histograms[p] = Counter(losses.values())
    assert len(good) == 28
    assert histograms == {2:{12:12,16:3}, 3:{6:8,12:8,13:16,16:16,18:24,20:8}}
    print("Cut losses per nonzero Fourier mode:", histograms)
