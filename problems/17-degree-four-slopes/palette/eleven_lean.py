"""Generate the finite input and run the pinned Lean coordinate replay."""
from itertools import chain
import json
from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory
from eleven_quartic import representatives
from eleven_maximal import candidates


def main():
    here = Path(__file__).resolve().parent
    lean = here.parent/'lean'
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        copyfile(lean/'ElevenCoordinates.lean', root/'ElevenCoordinates.lean')
        copyfile(lean/'lean-toolchain', root/'lean-toolchain')
        with (root/'ElevenInput.txt').open('w') as output:
            for graphs, filename in [(representatives(), 'eleven-quartic-points.jsonl'),
                                     (list(candidates()), 'eleven-deficient-points.jsonl')]:
                rows = (here/filename).read_text().splitlines()
                assert len(rows) == len(graphs)
                for edges, row in zip(graphs, rows):
                    points = json.loads(row)
                    assert len(points)==11 and all(len(p)==2 for p in points)
                    print(*chain.from_iterable(points), *(11*u+v for u,v in edges), file=output)
        subprocess.run(['lean', str(root/'ElevenCoordinates.lean')], cwd=root, check=True)


if __name__ == '__main__':
    main()
