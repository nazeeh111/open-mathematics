"""Construct all seven admissible linear parities on the relation cycles."""
from pathlib import Path
import json
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'elementary'))
from close import insert, read_data, total
from oracle import Basis, I, mul, rank_two


def compute(basis):
    data = HERE.parent / 'elementary'
    dim, projection = read_data(zlib.decompress((data / 'quotient.z').read_bytes()), False)
    module = json.loads((data / 'module-data.json').read_text())
    assert dim == module['dimension'] == 113
    pivots = {}
    for action in module['actions'].values():
        for i, col in enumerate(action):
            insert(pivots, int(col, 16) ^ (1 << i))
    assert len(pivots) == 105

    def square(word):
        end, chords = basis.traverse(0, word * 2)
        assert end == 0
        return total(projection[abs(c)-1] for c in chords)

    for i, g in enumerate(basis.group):
        if mul(g, g) == (0, I) and not (g[1] == I and rank_two(g[0])):
            insert(pivots, square(basis.word_at(i)))
    assert len(pivots) == 106
    dual = []
    for free in range(dim):
        if free + 1 in pivots:
            continue
        functional = 1 << free
        for pivot, row in sorted(pivots.items()):
            functional |= ((functional & row).bit_count() % 2) << (pivot - 1)
        assert all((functional & v).bit_count() % 2 == 0 for v in pivots.values())
        dual.append(functional)

    def evaluate(v):
        return sum(((f & v).bit_count() % 2) << i for i, f in enumerate(dual))
    target = evaluate(square('x'))
    assert len(dual) == 7 and target

    # Start with cochains on the positive Cayley edges, then replace each
    # odd polygon by spokes with the same differences along its boundary.
    n = 3 * len(basis.group)
    labels = bytearray(n)
    for edge, col in zip(basis.chords, projection, strict=True):
        labels[edge] = evaluate(col)
    for edge, path in basis.omit.items():
        labels[edge] = total(labels[e] for e in path)
    spokes = labels.copy()
    for edge, path in basis.omit.items():
        kind = edge % 3
        cycle = [*reversed(path), edge]
        v = 0
        for e in cycle:
            spokes[e] = v
            v ^= labels[e]
        assert not v
        for e in cycle:
            i = e // 3
            assert spokes[e] ^ spokes[3*basis.next[i][kind]+kind] == labels[e]

    # Average the binary cochains over the order-five left action. Since
    # every dual functional is invariant on cycles, this preserves it.
    averaged = bytearray(n)
    shift = [basis.ids[mul(basis.gens[2], g)] for g in basis.group]
    for i in range(len(shift)):
        indices = [i]
        for _ in range(4):
            indices.append(shift[indices[-1]])
        assert shift[indices[-1]] == i
        for kind in range(3):
            averaged[3*i+kind] = total(spokes[3*j+kind] for j in indices)
    # Check the new cochains on the whole cycle space. Their difference
    # from the original Cayley cochains must be a vertex coboundary.
    potential = [None] * len(shift)
    potential[0] = 0
    for i, steps in enumerate(basis.next):
        for k, j in enumerate(steps):
            bit = averaged[3*i+k]
            if k:
                bit ^= averaged[3*j+k]
            predicted = potential[i] ^ bit ^ labels[3*i+k]
            if potential[j] is None:
                potential[j] = predicted
            assert potential[j] == predicted
    assert averaged[0] ^ averaged[3*basis.next[0][0]] == target
    return target, averaged


if __name__ == '__main__':
    target, labels = compute(Basis())
    print('Dimensions after fourth powers, conjugation differences, bad squares: 113, 8, 7')
    print(f'Target coordinates: {target:#04x}; detecting parities: 64')
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_bytes(labels)
