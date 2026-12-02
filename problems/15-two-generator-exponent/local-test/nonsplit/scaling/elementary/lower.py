"""Independent split extension giving a concrete quotient of the elementary kernel."""

from pathlib import Path
import json, sys
from close import insert, total, bits
from scan import Transfers, mul

base = Path(__file__).resolve().parents[3] / "free-class-two"
sys.path.insert(0, str(base))
from compressed import decompose


def main():
    T = Transfers()
    B = T.B
    _, group, idx = decompose(15360)
    rows = json.loads((base / "linear-15360.json").read_text())
    piv = {}
    for rr in rows:
        insert(piv, total(1 << i for i in rr))
    old = []
    d = 0
    for i in range(len(group)):
        if i + 1 in piv:
            old.append(total(old[j] for j in bits(piv[i + 1] ^ (1 << i))))
        else:
            old.append(1 << d)
            d += 1
    assert d == 82
    y = [old[idx[g]] for g in B.group]
    edges = []
    for i, nexts in enumerate(B.next):
        edges.append((y[i], (y[i] ^ y[nexts[1]]) << d, (y[i] ^ y[nexts[2]]) << (2 * d)))
    p = [0] * len(B.group)
    for i, (parent, s) in B.parent.items():
        if i:
            j = "xadXAD".index(s)
            p[i] = p[parent] ^ edges[parent if j < 3 else i][j % 3]
    span = {}
    for chord in B.chords:
        i, j = divmod(chord, 3)
        insert(span, p[i] ^ edges[i][j] ^ p[B.next[i][j]])
    print(
        "Explicit split-extension cycle image over the 82-dimensional group algebra quotient:",
        len(span),
    )

    for order, g in ((3, B.gens[1]), (5, B.gens[2])):
        subgroup = [B.group[0]]
        for _ in range(order - 1):
            subgroup.append(mul(subgroup[-1], g))
        assert len(set(subgroup)) == order and mul(subgroup[-1], g) == B.group[0]
        image = {}
        for v in group:
            insert(image, total(old[idx[mul(v, h)]] for h in subgroup))
        print("Right norm rank for cyclic subgroup of order", order, ":", len(image))


if __name__ == "__main__":
    main()
