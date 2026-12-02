"""Evaluate verified binary dependencies in the 6,441-dimensional output."""
import json
from pathlib import Path
import sys
import zlib
from oracle import Basis

sys.path.insert(0, str(Path(__file__).resolve().parent / "elementary"))
from close import bits, read_data

sys.path.insert(0, str(Path(__file__).resolve().parent / "tensor"))
from project import apply as project_tensor, load as load_tensor


def square_tensor(v):
    """Pack lower triangular rows of v tensor v, including the diagonal."""
    tensor = 0
    for j in bits(v):
        tensor |= (v & ((1 << (j + 1)) - 1)) << (j * (j + 1) // 2)
    return tensor


def aggregate(basis, words):
    entries = {}
    for word in words:
        row = basis.row(word)
        if row["kind"] != "bad":
            raise ValueError("the relation list must contain only bad words")
        for group in row["scaled_mod4"].values():
            for *indices, c in group:
                key = tuple(indices)
                entries[key] = (entries.get(key, 0) + c) % 4
    return entries


def image(entries, projection):
    out = 0
    for indices, coefficient in entries.items():
        if coefficient % 2:
            raise ValueError("the input rows have nonzero sum modulo two")
        if coefficient != 2:
            continue
        u = projection[indices[0] - 1]
        if len(indices) == 1:
            out ^= square_tensor(u)
        else:
            v = projection[indices[1] - 1]
            out ^= square_tensor(u ^ v) ^ square_tensor(u) ^ square_tensor(v)
    return out


def main():
    dimension, projection = read_data(zlib.decompress(
        (Path(__file__).parent / "elementary" / "quotient.z").read_bytes()), False)
    assert dimension == 113
    basis = Basis()
    residual_dimension, residual_columns = load_tensor()
    for line in sys.stdin:
        request = json.loads(line)
        if request.get("target"):
            value = image({(1,): 2}, projection)
        else:
            value = image(aggregate(basis, request["words"]), projection)
        print(json.dumps({"dimension": dimension*(dimension+1)//2,
                          "set_bits": list(bits(value)),
                          "residual_dimension": residual_dimension,
                          "residual_hex": hex(project_tensor(residual_columns, value))}))


if __name__ == "__main__":
    main()
