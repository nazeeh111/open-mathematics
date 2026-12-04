"""Emit a self-contained Lean replay of the 433 graph path certificates.

From the problem folder:
    python3 lean/prime27.py /path/to/nonham50c4.pc > Prime27Replay.lean
    lean -j 2 Prime27Replay.lean

Use Lean 4.19.0. The Python reader and path search need Python 3.10+ and C++17.
No generated graph data are required in the repository.
"""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import sys


HERE = Path(__file__).resolve().parent


def emit(source):
    census = run_path(str(HERE.parent / 'catalogue' / 'order27-paths.py'))
    data = source.read_bytes()
    if sha256(data).hexdigest() != census['DIGEST']:
        raise ValueError('unexpected catalogue')
    lines = census['generate'](source).splitlines()
    census['verify'](data, iter(lines))
    lines = iter(lines)
    print((HERE / 'Prime27.lean').read_text())
    print('open Prime27\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0')
    count = 0
    for i in range(126):
        start = len(census['HEADER']) + 201*i + 1
        rotation = [[v-1 for v in data[offset:offset+3]]
                    for offset in range(start, start+200, 4)]
        print(f'def rot{i} : Rotation := {rotation}')
        for k, line in enumerate(lines):
            if line == '0':
                break
            _, size, *order = map(int, line.split())
            labels = [v-1 for v in order]
            face, path = labels[:size], labels[size:]
            print(f'theorem rec{i}_{k} : FaceDeletionPath rot{i} {face} {path} '
                  ':= sound (by decide)')
            count += 1
    if count != 433:
        raise ValueError('unexpected number of certificates')
    print('#print axioms rec125_0')


if __name__ == '__main__':
    emit(Path(sys.argv[1]))
