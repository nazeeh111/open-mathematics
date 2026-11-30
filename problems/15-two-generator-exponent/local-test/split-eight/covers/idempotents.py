"""Verify a four-term reconstruction of the good power by bounded-rank retracts."""
import json
from test import Covers, I, folder, bits, xor
from sylow import table
from good_inputs import Basis
from fourier import normal_table


def main():
    c = Covers()
    S = sorted({h for _, h in c.G})
    identity = 1 << S.index(I)
    products = [[1 << S.index(table[g][h]) for h in S] for g in S]

    def mult(a, b):
        return xor(xor(products[i][j] for j in bits(b)) for i in bits(a))

    E = [0xFF309F0FF50FC65, 0x6AF350C50CC6A63, 0x247D42124211187,
         0x95F16F68A03650A, 0xFFF00F0F0F000, 0xFA0FFFC06F0F536, 0xDEBFED7F7BEF7BD]
    assert xor(E) == identity
    ranks = []
    for i, e in enumerate(E):
        assert all(mult(e, f) == (e if i == j else 0) for j, f in enumerate(E))
        basis = Basis()
        for j in range(60):
            basis.insert(mult(1 << j, e))
        ranks.append(len(basis))
    assert sum(ranks) == 60
    print("orthogonal left-ideal dimensions", ranks)

    rel = {}
    for spec in json.loads((folder / "valid-basis.json").read_text()):
        x = c.eval(spec)
        while x and x.bit_length() in rel:
            x ^= rel[x.bit_length()]
        assert x
        rel[x.bit_length()] = x
    normal = normal_table(rel)

    def good(e):
        v = xor(c.p[c.ids[0, S[j]]] ^ c.p[c.ids[I, S[j]]] for j in bits(e))
        return xor(normal[j] for j in bits(c.tens(v, v)))

    terms = [(2,), (1, 2), (1, 3), (2, 3)]
    idempotents = [xor(E[i] for i in t) for t in terms]
    assert all(mult(e, e) == e for e in idempotents)
    assert good(identity) and all(good(e) for e in idempotents)
    assert good(identity) == xor(good(e) for e in idempotents)
    dimensions = [sum(ranks[i] for i in t) for t in terms]
    print("four-term reconstruction", terms, "dimensions", dimensions)
    print("kernel generator bounds", [256 * r for r in dimensions])


if __name__ == "__main__":
    main()
