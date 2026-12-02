"""Exact Fourier-frequency audit for a Bell-encoded [4,2] MDS ansatz."""

from collections import Counter
from itertools import product


def codeword(p, v):
    x, z, y, w = v
    # omega^2 = -omega-1 in F4, or -1 in F9.
    omega_b = (-w, y-w if p == 2 else y)
    return ((x, z), (y, w), ((x+y) % p, (z+w) % p),
            ((x+omega_b[0]) % p, (z+omega_b[1]) % p))


def basis(p):
    return tuple(codeword(p, tuple(int(i == j) for i in range(4))) for j in range(4))


def characters(p, displacement):
    """Rows of the two possible split-site characters and the intact label map."""
    delta = codeword(p, displacement)
    columns = basis(p)
    split = [
        (
            tuple((-dz * v[i][0]) % p for v in columns),
            tuple((-dx * v[i][1]) % p for v in columns),
        ) for i, (dx, dz) in enumerate(delta)
    ]
    label = [
        tuple(tuple(v[i][component] for v in columns) for component in range(2))
        for i in range(4)
    ]
    return delta, split, label


def offsets(p, rows):
    return {
        tuple((a*x+b*y) % p for x, y in zip(*rows))
        for a, b in product(range(p), repeat=2)
    }


def orientations(p, split, sites):
    for choices in product((0, 1), repeat=len(sites)):
        yield tuple(sum(split[i][option][j] for i, option in zip(sites, choices)) % p
                    for j in range(4))


def forbidden(dx2, dx3):
    d2, s2, l2 = characters(2, dx2)
    d3, s3, l3 = characters(3, dx3)
    sites = tuple(range(4))
    out = set(zip(orientations(2, s2, sites), orientations(3, s3, sites)))
    for absent in sites:
        if d2[absent] != (0, 0) or d3[absent] != (0, 0):
            continue
        for intact in sites:
            if intact == absent:
                continue
            split = [i for i in sites if i not in (absent, intact)]
            for r2, r3 in zip(orientations(2, s2, split), orientations(3, s3, split)):
                for k2, k3 in product(offsets(2, l2[intact]), offsets(3, l3[intact])):
                    out.add((tuple((a+b) % 2 for a, b in zip(r2, k2)),
                             tuple((a+b) % 3 for a, b in zip(r3, k3))))
    return out



def verify_qubit_gram():
    zero = (0, 0, 0, 0)
    exceptional = {
        (0, 1, 1, 1): 1,
        (1, 0, 0, 1): 0,
        (1, 1, 1, 0): 0,
    }
    indices = tuple(product(range(2), repeat=4))
    for shift in indices:
        if shift == zero:
            continue
        frequencies = forbidden(shift, zero)
        allowed = {k for k in indices if (k, zero) not in frequencies}
        expected = set()
        if shift in exceptional:
            expected = {k for k in indices
                        if sum(a*b for a, b in zip(shift, k)) % 2 == exceptional[shift]}
        assert allowed == expected, shift
    assert all(sum(v[i] for v in exceptional) % 2 == 0 for i in range(4))
    return exceptional

def main():
    zero = (0, 0, 0, 0)
    shifts = tuple(product(range(2), repeat=4)), tuple(product(range(3), repeat=4))
    spectra = Counter()
    pure_shift_hits = Counter()
    for a, b in product(*shifts):
        if a == b == zero:
            continue
        frequencies = forbidden(a, b)
        sector = "qubit only" if b == zero else "qutrit only" if a == zero else "mixed"
        spectra[sector, len(frequencies)] += 1
        if a == zero or b == zero:
            pure_shift_hits[sector, (zero, zero) in frequencies] += 1
    print("qubit Gram exceptional shifts and Fourier parities:", verify_qubit_gram())
    print("forbidden frequency counts by shift type")
    for label, n in sorted(spectra.items()):
        print(*label, n)
    print("zero-frequency membership for pure shifts")
    for label, n in sorted(pure_shift_hits.items()):
        print(*label, n)


if __name__ == "__main__":
    main()
