"""Identify the matrix quotient and odd-order norms in the conjugate target span."""
import json
from pathlib import Path
import zlib
from even_image import load_tensor, project_tensor, square_tensor
from close import insert, read_data, substitution, total
from sylow import I, table


def main():
    root = Path(__file__).parent / 'elementary'
    data = json.loads((root / 'module-data.json').read_text())
    actions = [substitution([int(s, 16) for s in data['actions'][g]]) for g in 'xad']
    _, cols = read_data(zlib.decompress((root / 'quotient.z').read_bytes()), False)
    _, projection = load_tensor()
    vectors, matrices = [cols[0]], [I]
    ids = {cols[0]: 0}
    permutations = [[], [], []]
    for i, v in enumerate(vectors):
        for act, perm, linear in zip(actions, permutations, (I, 45, 47)):
            w, h = act(v), table[linear][matrices[i]]
            if w not in ids:
                ids[w] = len(vectors)
                vectors.append(w)
                matrices.append(h)
            j = ids[w]
            assert matrices[j] == h
            perm.append(j)
    targets = [project_tensor(projection, square_tensor(v)) for v in vectors]
    assert len(set(targets)) == len(targets) == 240

    def rank(rows):
        basis = {}
        for row in rows:
            insert(basis, row)
        return len(basis)

    assert rank(targets) == rank((t << 8) | h for t,h in zip(targets, matrices)) == 19
    assert rank(matrices) == 8
    print('Conjugate target space: 19; matrix image: 8; kernel: 11.')

    def norm_indices(i, perm, order):
        orbit = []
        for _ in range(order):
            orbit.append(i)
            i = perm[i]
        assert i == orbit[0] and len(set(orbit)) == order
        return frozenset(orbit)

    def closure(seed, visited, pivots, stop_at=None):
        if seed in visited:
            return
        queue = [seed]
        visited.add(seed)
        for row in queue:
            insert(pivots, total(targets[j] for j in row))
            if stop_at is not None and len(pivots) == stop_at:
                return
            for perm in permutations:
                translated = frozenset(perm[j] for j in row)
                if translated not in visited:
                    queue.append(translated)
                    visited.add(translated)

    for n, perm in ((3, permutations[1]), (5, permutations[2])):
        norm = norm_indices(0, perm, n)
        invariant, primitive = {}, {}
        closure(norm, set(), invariant)
        closure(norm - {0}, set(), primitive)
        assert (len(invariant), len(primitive)) == (5, 14)
        assert rank([*invariant.values(), *primitive.values()]) == 19
        visited, pivots = set(), {}
        for i in range(len(targets)):
            s = norm_indices(i, perm, n)
            assert total(matrices[j] for j in s) == 0
            closure(s, visited, pivots, stop_at=11)
            if len(pivots) == 11:
                break
        assert len(pivots) == 11
        print(f'Order {n}: distinguished norm and complement span 5 + 14; all conjugated norms span 11.')


if __name__ == '__main__':
    main()
