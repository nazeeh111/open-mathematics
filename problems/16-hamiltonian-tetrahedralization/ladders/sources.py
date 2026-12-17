"""Optional comparison of the 207 rotation records with their inputs.

Pass the directory containing McKay's planar_code files nonham42m4.pc,
nonham44m4.pc, nonham46m4.pc, nonham48m4.pc, and nonham50c4.pc.
The larger two orders use the repository's existing rotation records.
"""
from hashlib import sha256
import json
from pathlib import Path
from string import ascii_letters, digits
import sys

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

HERE = Path(__file__).resolve().parent
OLDER = HERE.parent/'catalogue'


def compare(directory):
    expected = {name: digest for digest, name in
                (row.split() for row in (OLDER/'inputs.sha256').read_text().splitlines())}
    expected['nonham50c4.pc'] = '5c97291dc37ca3e8241ca10842491d75b409f3141a04de223795714530c471b1'
    lines = (HERE/'catalogue.txt').read_text().splitlines()
    checked = 0
    for n in range(42, 56, 2):
        rows = {v[0]: v[2:] for v in (list(map(int, z.split())) for z in lines)
                if v[1] == n}
        if n <= 50:
            name = f'nonham{n}m4.pc' if n < 50 else 'nonham50c4.pc'
            data = (directory/name).read_bytes()
            assert sha256(data).hexdigest() == expected[name]
            header = b'>>planar_code<<'
            assert data.startswith(header)
            data = data[len(header):]
            stride = 4*n+1
            assert not len(data) % stride
            for index, saved in rows.items():
                assert 1 <= index <= len(data)//stride
                graph = data[(index-1)*stride:index*stride]
                assert graph[0] == n and not any(graph[4::4])
                values = [x-1 for x in graph[1:] if x]
                assert values == saved
            if n == 50:
                assert len(rows) == len(data)//stride
        else:
            src = json.loads((OLDER/f'order{n//2+2}-girth.json').read_text())
            assert sorted(rows) == list(range(1, len(src)+1))
            for j, graph in enumerate(src, 1):
                values = [(ascii_letters + digits).index(x)
                          for x in graph['rotation'] if not x.isspace()]
                assert rows[j] == values
        print(n, len(rows), 'rotations agree')
        checked += len(rows)
    assert checked == len(lines) == 207


if __name__ == '__main__':
    compare(Path(sys.argv[1]))
