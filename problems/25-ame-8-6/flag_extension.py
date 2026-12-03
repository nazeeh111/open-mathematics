"""Exact Bell-sector transition ranks for the Pandya tensor."""
from itertools import permutations, product
from pathlib import Path
import re

P = 97
SQRT2 = next(v for v in range(P) if v*v % P == 2)


def table():
    source = Path(__file__).with_name('ring_search.cpp').read_text()
    data = source.split('const char* officers[]={')[1].split('};')[0]
    entries = []
    for pos,cell in enumerate(re.findall('"([^"]+)"',data)):
        for sign,a,b in re.findall(r'([+*-])(\d)(\d)',cell):
            entries.append(((*divmod(pos,6),int(a),int(b)),{'+':1,'-':-1,'*':SQRT2}[sign]))
    assert len(entries)==60
    return entries


def rank(rows):
    pivots = {}
    for row in rows:
        for j in range(36):
            scale = row[j] % P
            if not scale:
                continue
            if j not in pivots:
                inverse = pow(scale, -1, P)
                pivots[j] = [x * inverse % P for x in row]
                break
            row = [(x - scale*y) % P for x, y in zip(row, pivots[j])]
    return len(pivots)


def transition(entries, translated, logical, image=None, scales=None):
    # Each row specifies a site and a matrix unit acting on it.
    rows = [[0]*36 for _ in range(4*36)]
    if image is None:
        image = [(k+1) % 6 for k in range(6)]
    if scales is None:
        scales = [1]*6
    outputs = [i for i in range(4) if i != logical]
    for bra, bra_coeff in entries:
        for unshifted, ket_coeff in entries:
            ket = list(unshifted)
            ket[translated] = image[ket[translated]]
            differing = [i for i in outputs if bra[i] != ket[i]]
            if len(differing) > 1:
                continue
            for i in differing or outputs:
                matrix_unit = 36*i + 6*bra[i] + ket[i]
                rows[matrix_unit][6*bra[logical] + ket[logical]] += bra_coeff*ket_coeff*scales[unshifted[translated]]
    return rank(rows)


if __name__ == '__main__':
    entries = table()
    for translated, logical in product(range(4), repeat=2):
        if translated == logical:
            continue
        value = transition(entries, translated, logical)
        assert value == 36
        print(translated, logical, value)


def relabelled():
    entries = table()
    root = next(z for z in range(2,P) if pow(z,3,P) == P-1 and pow(z,2,P) != 1)
    hist = {}
    for translated, logical in permutations(range(4),2):
        counts = {}
        for tail in permutations(range(1,6)):
            lab = (0,)+tail
            for shift, phase in ((1,0),(1,1),(2,0)):
                image = [lab[(lab.index(x)+shift)%6] for x in range(6)]
                scales = [pow(root,phase*lab.index(x),P) for x in range(6)]
                if transition(entries,translated,logical,image,scales)==36:
                    break
            else:
                raise AssertionError((translated,logical,lab))
            key = (shift,phase)
            counts[key] = counts.get(key,0)+1
        hist[translated,logical] = counts
        print(translated,logical,counts,flush=True)
    return hist


if __name__ == '__main__':
    import sys
    if '--relabelled' in sys.argv:
        relabelled()
