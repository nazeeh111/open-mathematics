"""Count four-square supports by the binary span of their determinant values."""
from collections import Counter
from itertools import combinations
from oracle import Basis
from sylow import I, MUL, mul


def determinant(v):
    return MUL[v & 3][v >> 6] ^ MUL[v >> 4 & 3][(v >> 2) & 3]


def main():
    basis = Basis()
    by_linear_part = {}
    for g in basis.group:
        square = mul(g,g)
        if square[1] == I and square[0] and g[1] != I:
            by_linear_part.setdefault(g[1],set()).add(square[0])
    squares = sorted(set.union(*by_linear_part.values()))
    assert len(squares) == 75 and all(determinant(t)==0 for t in squares)
    # A Sylow subgroup of the linear complement has one common fixed line.
    lines = {frozenset(s) for s in by_linear_part.values()}
    assert len(lines)==5 and all(len(s)==15 for s in lines)
    assert all(all(determinant(v^w)==0 for v,w in combinations(s,2)) for s in lines)
    # Bits 1,2,3 record nonzero determinants. Two distinct ones span F4.
    masks = {(i,j): (1 << determinant(i^j)) & 14 for i,j in combinations(squares,2)}
    counts = Counter()
    for a,b,c,d in combinations(squares,4):
        mask = masks[a,b]|masks[a,c]|masks[a,d]|masks[b,c]|masks[b,d]|masks[c,d]
        counts[14 if mask.bit_count()>=2 else mask] += 1
    print("Determinant span counts (zero, <1>, <omega>, <omega+1>, full):",
          [counts[k] for k in (0,2,4,8,14)])
    print("Four-square sets whose span can supply determinant one:",counts[2]+counts[14])
    print("Common-image planes from Sylow subgroups:",len(lines))


if __name__ == "__main__":
    main()
