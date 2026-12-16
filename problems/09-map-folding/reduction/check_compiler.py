"""Compare CompileCases.lean line by line with fixed physical instances."""

import json
from pathlib import Path
import sys

from blocks import BLOCKS, GUARD, JOINT, TEMPLATES
from promises import WINDOW
from reduce_map import Formula, Map


def profile(clauses):
    grid = Map(Formula(clauses).reduce(reserve=True))
    signs = ''.join('+' if b else '-' for b in grid.strip.forward)
    return ' '.join([str(grid.n), signs, *(w[3:-1:3] for w in grid.words)])


def main():
    pair = json.loads(Path(__file__).with_name('pair.json').read_text())
    expected = [pair[t]['labels'] for t in ('fold', 'nofold')]
    expected.extend([profile([[1, 1, 1]]), profile([[1, 1, 1], [-1, -1, -1]]),
                     profile([[1, -2, 3], [-3, 2, -1]])])
    expected.extend('/'.join(BLOCKS[x]) for x in 'GgXYZAa')
    words = (GUARD, JOINT, WINDOW, *TEMPLATES[2].values(), *TEMPLATES[3].values())
    expected.extend(','.join(map(str, seq)) for seq in words)
    expected.extend(['0,1,2', '2,1,0'])
    if Path(sys.argv[1]).read_text().splitlines() != expected:
        raise ValueError('Lean compiler output differs from the physical pair, formula profiles or printed data')
    print('Lean and Python agree on the physical pair, three programs, all block tables and sparse renaming.')

    if len(sys.argv) == 3:
        fold = pair['fold']
        ranks = [0] * (3 * fold['width'])
        for i, cell in enumerate(fold['stack']):
            ranks[cell] = i
        if sorted(ranks) != list(range(len(ranks))):
            raise ValueError('positive example requires a permutation')
        witness = ' '.join(map(str, ranks))
        for key in ('fold', 'nofold'):
            (Path(sys.argv[2]) / (key + '.txt')).write_text(
                pair[key]['labels'] + '\n' + witness + '\n', encoding='ascii')


if __name__ == '__main__':
    main()
