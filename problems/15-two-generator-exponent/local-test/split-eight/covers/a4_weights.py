"""Necessary even-coordinate test for weighted point-stabilizer characters."""
import json
import sys
from itertools import product
from fourier import normal_table
from local_substitution import packed
from test import C, Covers, I, bits, folder, mul, xor
from sylow import table


def put(rows, v):
    while v and (w := rows.get(v.bit_length())) is not None:
        v ^= w
    if v:
        rows[v.bit_length()] = v
    return v


def main():
    c = Covers()
    basis = {}
    for source in json.loads((folder / "valid-basis.json").read_text()):
        assert put(basis, c.eval(source))
    normal = normal_table(basis)
    free = [j for j in range(3403) if j + 1 not in basis]
    size = len(free)
    assert size == 168
    def red(v):
        return xor(normal[i] for i in bits(v))
    d = c.p[0] ^ c.p[c.ids[I, I]]
    goal = red(c.tens(d, d))

    actions = {}
    for side in ("L", "R", "C"):
        matrices = (69, 73, 194) if side != "C" else (69, 45, 130)
        for j, h in enumerate(matrices):
            if side == "R" and "--distinct" in sys.argv:
                swap = 20
                h = table[table[swap][h]][swap]
            def fn(g):
                if side == "L":
                    return mul((0, h), g)
                if side == "R":
                    return mul(g, (0, h))
                return (table[g[0]][h], g[1])
            mat = packed([c.p[c.ids[fn(c.G[i])]] for i in c.rem])
            c.lib.action82.argtypes = [C.POINTER(C.c_uint64)] * 3
            vals = []
            for k in free:
                coeff = (C.c_uint64*54).from_buffer_copy((1 << k).to_bytes(432, "little"))
                out = (C.c_uint64*164)()
                c.lib.action82(mat, coeff, out)
                v = 0
                for a in range(81,-1,-1):
                    v = (v << (82-a)) | ((int(out[2*a]) | (int(out[2*a+1]) << 64)) >> a)
                vals.append(red(v))
            actions[side, j] = vals

    def scalar(v, power):
        if power == 0:
            return v
        if power == 1:
            return v << size
        return v ^ (v << size)

    def omega(v):
        left = v & ((1 << size) - 1)
        right = v >> size
        return right ^ ((left ^ right) << size)

    for left, right, scale in product(range(3), range(3), (1, 2)):
        rows = {}
        for (side,j), columns in actions.items():
            power = ({"L": left, "R": right, "C": scale}[side] if j == 2 else 0)
            for k, col in enumerate(columns):
                v = col ^ scalar(1<<k, power)
                put(rows, v)
                put(rows, omega(v))
        dim2 = 2*size - len(rows)
        assert dim2 % 2 == 0
        survives = bool(put(rows, goal))
        print(left, right, scale, "dimension_F4",dim2//2,"target",survives, flush=True)


if __name__ == "__main__":
    main()
