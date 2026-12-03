"""Generate the finite input and run the pinned Lean coordinate replay."""
from itertools import chain
import argparse
import json
from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory
from eleven_quartic import representatives
from eleven_maximal import candidates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--order', type=int, choices=(11, 12), default=11)
    order = parser.parse_args().order
    if order == 12:
        from twelve_quartic import representatives as regular_cases
        from twelve_deficient import constructions as deficient_cases
        name, count = 'twelve', 21207
    else:
        regular_cases, deficient_cases = representatives, candidates
        name, count = 'eleven', 3853
    here = Path(__file__).resolve().parent
    lean = here.parent/'lean'
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        copyfile(lean/'ElevenCoordinates.lean', root/'ElevenCoordinates.lean')
        copyfile(lean/'lean-toolchain', root/'lean-toolchain')
        (root/'CoordinateOrder.txt').write_text(str(order))
        (root/'CoordinateCount.txt').write_text(str(count))
        with (root/'ElevenInput.txt').open('w') as output:
            for graphs, filename in [(regular_cases(), f'{name}-quartic-points.jsonl'),
                                     (list(deficient_cases()), f'{name}-deficient-points.jsonl')]:
                rows = (here/filename).read_text().splitlines()
                assert len(rows) == len(graphs)
                for edges, row in zip(graphs, rows):
                    points = json.loads(row)
                    assert len(points)==order and all(len(p)==2 for p in points)
                    print(*chain.from_iterable(points), *(order*u+v for u,v in edges), file=output)
        subprocess.run(['lean', str(root/'ElevenCoordinates.lean')], cwd=root, check=True)


if __name__ == '__main__':
    main()
