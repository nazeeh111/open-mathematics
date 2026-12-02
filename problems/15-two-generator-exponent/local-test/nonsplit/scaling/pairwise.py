"""Compute the diagonal quotient which all pairwise order-four dependencies miss."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).parent / "elementary"))
from module import load_module
from close import insert, total
from sylow import I, MUL, mul, rank_two


def reduce(pivots, v):
    for i in sorted(pivots, reverse=True):
        if (v >> (i-1)) & 1:
            v ^= pivots[i]
    return v


def main():
    module = load_module()
    quotient = module.B
    pivots = {}
    # Bad involutions generate Q. Differences between their lift-square
    # offsets impose (q-1)W and hence the full augmentation subspace.
    for _, cols in module.translated_chords():
        for i, j in enumerate(module.section):
            insert(pivots, cols[j] ^ (1 << i))
    coinvariants = module.d - len(pivots)
    for i, g in enumerate(quotient.group):
        if mul(g,g) != quotient.group[0] or (g[1] == I and rank_two(g[0])):
            continue
        end, letters = quotient.traverse(0, quotient.word_at(i)*2)
        assert end == 0
        insert(pivots, total(module.p[abs(s)-1] for s in letters))
    target = reduce(pivots, module.p[0])
    assert target
    determinants = {}
    for i, (v,h) in enumerate(quotient.group):
        if h != I or not rank_two(v):
            continue
        determinant = MUL[v & 3][v >> 6] ^ MUL[v >> 4 & 3][v >> 2 & 3]
        end, letters = quotient.traverse(0, quotient.word_at(i)*2)
        assert end == 0
        vector = reduce(pivots, total(module.p[abs(s)-1] for s in letters))
        assert vector == determinants.setdefault(determinant,vector)
    assert len(set(determinants.values())) == 3 and total(determinants.values()) == 0
    print("Coinvariant dimension:", coinvariants)
    print("Dimension after the bad involution square offsets:", module.d-len(pivots))
    print("Target residue:", hex(target))
    print("Square residues at determinants 1, omega, omega+1:",
          [hex(determinants[i]) for i in (1,2,3)])


if __name__ == "__main__":
    main()
