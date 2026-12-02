"""Check whether an equivariant map to the natural module can see a target."""
import json
from pathlib import Path
import sys
import zlib
from project import load
from verify import basis_images, square, transform

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'elementary'))
from close import insert, read_data
from sylow import I, table


def main():
    dim, columns = load()
    project = transform(columns)
    section = {image:i for i, image in enumerate(columns) if image.bit_count() == 1}
    data = json.loads((ROOT / 'elementary/module-data.json').read_text())
    _, base = read_data(zlib.decompress((ROOT / 'elementary/quotient.z').read_bytes()), False)
    target = project(square(base[0]))
    pivots = {}
    for letter, h in zip('xad', (I, 45, 47)):
        elementary_action = [int(v, 16) for v in data['actions'][letter]]
        tensor_action = list(basis_images(elementary_action, data['dimension']))
        # Encode a vector in the natural four-dimensional binary module as
        # the first column of a packed matrix to apply the group action.
        positions = [0, 1, 4, 5]
        natural = [table[h][1 << j] for j in positions]
        for j in range(dim):
            col = project(tensor_action[section[1 << j]])
            for i, pos in enumerate(positions):
                # Unknowns are the four component functionals of a map.
                equation = col << (i*dim)
                for k, image in enumerate(natural):
                    if image & (1 << pos):
                        equation ^= 1 << (k*dim+j)
                insert(pivots, equation)
    free = 4*dim-len(pivots)
    for i in range(4):
        insert(pivots, target << (i*dim))
    assert free == 4*dim-len(pivots) == 28
    print('Equivariant maps to one natural column: dimension 28; all kill the target.')


if __name__ == '__main__':
    main()
