"""Compute the full space of values of good powers in the certified even quotient."""
from test import Covers, I, bits, folder, xor
from fourier import normal_table
import json


class Basis(dict):
    def remainder(self, x):
        for k in sorted(self, reverse=True):
            if (x >> (k - 1)) & 1:
                x ^= self[k]
        return x

    def insert(self, x):
        x = self.remainder(x)
        if x:
            self[x.bit_length()] = x
        return bool(x)


def main():
    c = Covers()
    rel = {}
    for spec in json.loads((folder / "valid-basis.json").read_text()):
        x = c.eval(spec)
        while x and x.bit_length() in rel:
            x ^= rel[x.bit_length()]
        assert x
        rel[x.bit_length()] = x
    normal = normal_table(rel)

    def red(x):
        return xor(normal[j] for j in bits(x))

    for a in (I, 130, 195):
        image = Basis()
        periods = Basis()
        for i, (v, h) in enumerate(c.G):
            x = c.p[i] ^ c.p[c.ids[v ^ a, h]]
            image.insert(x)
            periods.insert(x ^ c.p[c.ids[0,h]] ^ c.p[c.ids[a,h]])
        values = Basis()
        for x in image.values():
            values.insert(red(c.tens(x, x)))
            for y in image.values():
                values.insert(red(c.b(x, y)))
        traces = Basis()
        for z in periods.values():
            traces.insert(red(c.tens(z, z)))
            for x in image.values():
                traces.insert(red(c.b(z, x)))
        # Track linear combinations of inputs while reducing polarization rows.
        coordinates = list(image.values())
        pivots = {}
        polar_values = Basis()
        radical_values = Basis()
        output_bits = max(normal).bit_length()
        for x in coordinates:
            row = 0
            for j, y in enumerate(coordinates):
                value = red(c.b(x, y))
                polar_values.insert(value)
                row |= value << (output_bits * j)
            v = x
            while row and row.bit_length() in pivots:
                oldrow, oldv = pivots[row.bit_length()]
                row ^= oldrow
                v ^= oldv
            if row:
                pivots[row.bit_length()] = row, v
            else:
                radical_values.insert(red(c.tens(v, v)))
        input_dim = len(pivots) + len(radical_values)
        print("base scalar", a, "norm image", len(image),
              "base differences", len(periods), "value span", len(values),
              "new period relations", len(traces), "polar value rank", len(polar_values),
              "polar map rank", len(pivots), "square rank on radical", len(radical_values),
              "effective input dimension", input_dim, flush=True)


if __name__ == "__main__":
    main()
