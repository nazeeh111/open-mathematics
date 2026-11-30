"""Identify all good powers in the certified even quotient by matrix statistics."""

import json
from test import Covers, I, bits, folder, xor
from fourier import normal_table
from sylow import table, MUL
from good_inputs import Basis


def entries(m):
    return [(m >> j) & 3 for j in (0, 2, 4, 6)]


def cocycle(h):
    a, b, c, d = entries(h)
    u, v = MUL[a][b], MUL[c][d]
    return MUL[u][u] | (MUL[v][v] << 2)


def features(x):
    parity, m, v = x & 1, (x >> 1) & 255, x >> 9
    a, b, c, d = entries(m)
    u, w = v & 3, v >> 2
    det = MUL[a][d] ^ MUL[b][c]
    adj_v = (MUL[d][u] ^ MUL[b][w]) | ((MUL[c][u] ^ MUL[a][w]) << 2)
    return (
        parity | (det << 1) | ((parity * m) << 3) | ((parity * v) << 11) | (adj_v << 15)
    )


def reduce_pair(x, y, pivots):
    while x and x.bit_length() in pivots:
        col, val = pivots[x.bit_length()]
        x ^= col
        y ^= val
    return x, y


def main():
    c = Covers()
    matrices = sorted({h for _, h in c.G})
    rel = Basis()
    for spec in json.loads((folder / "valid-basis.json").read_text()):
        assert rel.insert(c.eval(spec))
    normal = normal_table(rel)

    def red(x):
        return xor(normal[j] for j in bits(x))

    for g in matrices:
        for h in matrices:
            v = cocycle(h)
            image = table[g][(v & 3) | ((v >> 2) << 4)]
            assert cocycle(table[g][h]) == cocycle(g) ^ (
                (image & 3) | ((image >> 4) << 2)
            )
    stats = [1 | (h << 1) | (cocycle(h) << 9) for h in matrices]
    lifts, kernel = {}, []
    for j, col in enumerate(stats):
        x, w = reduce_pair(col, 1 << j, lifts)
        if x:
            lifts[x.bit_length()] = x, w
        else:
            kernel.append(w)
    assert len(lifts) == 13 and len(kernel) == 47
    for a in (I, 130, 195):
        points = [c.p[c.ids[0, h]] ^ c.p[c.ids[a, h]] for h in matrices]
        image = Basis()
        for x in points:
            image.insert(x)
        for w in kernel:
            v = xor(points[j] for j in bits(w))
            assert not red(c.tens(v, v)) and all(
                not red(c.b(v, y)) for y in image.values()
            )
        cols = [
            xor(points[j] for j in bits(reduce_pair(1 << i, 0, lifts)[1]))
            for i in range(13)
        ]
        squares = [red(c.tens(v, v)) for v in cols]
        crosses = [[red(c.b(x, y)) for y in cols] for x in cols]

        def value(x):
            indices = list(bits(x))
            return xor(squares[i] for i in indices) ^ xor(
                crosses[i][j] for i in indices for j in indices if i < j
            )

        transform = {}
        for x in range(1 << 13):
            key, y = reduce_pair(features(x), value(x), transform)
            if key:
                transform[key.bit_length()] = key, y
            else:
                assert y == 0
        independent = Basis()
        assert all(independent.insert(y) for _, y in transform.values())
        assert len(independent) == 19
        print(
            "base scalar",
            a,
            "input rank",
            len(lifts),
            "kernel periods",
            len(kernel),
            "values checked",
            1 << 13,
            "feature and output rank",
            len(transform),
        )


if __name__ == "__main__":
    main()
