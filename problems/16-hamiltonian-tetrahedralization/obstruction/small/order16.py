"""Stream every order-16 minimum-degree-four polyhedron through the path verifier."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

plantri, checker = (str(Path(x).resolve()) for x in sys.argv[1:3])
parts = 16


def check_part(i):
    with subprocess.Popen([plantri, '-pc3m4a', '16', f'{i}/{parts}'],
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as gen:
        try:
            result = subprocess.run([checker, '16', '4', '--shard'], stdin=gen.stdout,
                                    stdout=subprocess.PIPE, check=True, text=True)
        finally:
            gen.stdout.close()
        if gen.wait() != 0:
            raise ValueError(f'generator failed on part {i}')
    n, d, total, simplicial, other, fans = map(int, result.stdout.split())
    if (n,d)!=(16,4) or simplicial+other!=total or not 0<=fans<=total:
        raise ValueError(f'invalid output on part {i}')
    print(i,total,simplicial,other,fans,flush=True)
    return total,simplicial,other,fans


with ThreadPoolExecutor(max_workers=4) as pool:
    counts = list(pool.map(check_part, range(parts)))
totals = tuple(map(sum, zip(*counts)))
if totals[0] != 31199068:
    raise ValueError(f'incomplete census: {totals}')
print('verified', *totals)
