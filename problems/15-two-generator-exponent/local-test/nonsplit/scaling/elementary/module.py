"""Export basis loops and column images for the exact elementary quotient."""

import json
from pathlib import Path
import zlib
from close import Projection, Transfers, read_data, substitution


def load_module():
    f = Path(__file__).with_name("quotient.z")
    d, p = read_data(zlib.decompress(f.read_bytes()), False)
    return Projection(Transfers(), d, p)


def data(M):
    result = {
        "dimension": M.d,
        "basis_word": [M.B.chord_loop(i + 1) for i in M.section],
        "actions": {},
    }
    for k, (s, vals) in enumerate(M.translated_chords()):
        col = [vals[i] for i in M.section]
        act = substitution(col)
        assert all(act(v) == w for v, w in zip(M.p, vals))
        result["actions"]["xad"[k]] = [hex(v) for v in col]
    return result


def main():
    M = load_module()
    print(json.dumps(data(M), separators=(",", ":")))


if __name__ == "__main__":
    main()
