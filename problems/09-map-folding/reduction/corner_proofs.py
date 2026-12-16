"""Replay the three short-end refutations and export them to Lean.

All three heads have odd width. Their first columns have even parity.
The masks and internal edge rules are the same as in the main reduction.
"""

import argparse
import gzip
from pathlib import Path
from unittest.mock import patch

from blocks import BLOCKS
from check_proofs import check_case
from corners import HEAD
from local import Case, directed, two


def join(f, x, y):
    for r in range(3):
        f.edges.append(directed(x.cell(r, 0), y.cell(r, 0), 1, r != 1))


def corner_cases():
    # These names occur only in these windows. Keep the ordinary block
    # alphabet untouched in callers that verify both sets of proofs.
    with patch.dict(BLOCKS, HEAD):
        f, x, y = two('cornerJoin', 'DgA', 'DgA')
        join(f, x, y)
        f.forbid.append(x.paired(y, 1, 0))
        g, a, b = two('cornerTest', 'IgA', 'JgA')
        g.require.extend(a.paired(b, k, 1) for k in (1, 2))
        h = Case('cornerCross')
        panels = [h.copy('DgA') for _ in range(4)]
        join(h, panels[0], panels[2])
        join(h, panels[1], panels[3])
        h.require.append([p.cell(r, c) for r, c in panels[0].sites(1)
                          for p in panels[::(-1)**(r+c)]])
    return f, g, h


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', type=Path)
    parser.add_argument('--proofs', type=Path,
                        default=Path(__file__).with_name('corner-proofs.gz'))
    args = parser.parse_args()
    with gzip.open(args.proofs, 'rt', encoding='ascii') as fin:
        start, *records = fin.read().split('c proof ')
    assert not start
    print('window  cells  clauses  derived  hints')
    for f, data in zip(corner_cases(), records, strict=True):
        print(f.name, f.n, *check_case(f, data, args.emit), flush=True)


if __name__ == '__main__':
    main()
