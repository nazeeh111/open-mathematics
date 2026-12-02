"""Compute the span that any successful target membership must contain."""
import json
from pathlib import Path
import zlib
from even_image import load_tensor, project_tensor, square_tensor
from close import insert, read_data, substitution


def main():
    root = Path(__file__).parent / "elementary"
    data = json.loads((root / "module-data.json").read_text())
    ops = [substitution([int(x, 16) for x in columns])
           for columns in data["actions"].values()]
    _, elementary = read_data(zlib.decompress((root / "quotient.z").read_bytes()), False)
    _, projection = load_tensor()
    orbit = [elementary[0]]
    seen = set(orbit)
    for v in orbit:
        for f in ops:
            w = f(v)
            if w not in seen:
                seen.add(w)
                orbit.append(w)
    targets = {project_tensor(projection, square_tensor(v)) for v in orbit}
    basis = {}
    for t in targets:
        insert(basis, t)
    assert (len(orbit), len(targets), len(basis)) == (240, 240, 19)
    print("240 conjugate targets span 19 binary dimensions in the residual space.")


if __name__ == "__main__":
    main()
