"""Bounded independent controls; compile executables before running.

./two_sided_test.py uses both coefficient and full-lag engines, compares
canonical ordered survivors, and tests every emitted survivor directly.
"""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from even_factors import splits


def run(exe, args):
    return subprocess.run([str(HERE / exe), *map(str, args)], check=True,
                          capture_output=True, text=True).stdout.splitlines()


def pairs(lines):
    return {line for line in lines if line.startswith('pair ')}


def validate(lines):
    for line in pairs(lines):
        _, _, _, ss, tt = line.split()
        s, t = int(ss, 16), int(tt, 16)
        v = s & t
        for x in (s, t):
            assert (x ^ int(f'{x:0136b}'[::-1], 2)) == (1 << 136) - 1
        for lag in range(1, 136):
            starts = s & (s >> lag)
            assert ((starts & (v ^ (v >> lag))).bit_count()
                    ^ starts.bit_count()) % 2 == 0


def main():
    count = 0
    for p, _ in splits(136):
        d = p.bit_length() - 1
        if d not in (9, 10, 33, 34, 49, 50, 57, 58, 65, 66):
            continue
        end = 1 << (d // 2)
        begin = max(0, end - 128)
        new = run('two_sided-sanitize', [hex(p), begin, end, '--emit'])
        validate(new)
        if d <= 62:
            old = run('short_factors', [d, d, '--p', hex(p), '--begin', begin,
                                        '--end', end, '--emit'])
            assert pairs(new) == pairs(old), (d, hex(p))
        count += 1
    for d, p, expected in ((65, '30000030303000003', 94),
                           (66, '50000050505000005', 120)):
        lines = run('two_sided', [p, 0, 4096, '--emit-all'])
        all_partitions = [x.replace('partition ', 'pair ', 1) for x in lines
                          if x.startswith('partition ')]
        assert len(all_partitions) == expected
        validate(all_partitions)
    new = run('two_sided', ['34b' , 0, 16, '--emit'])
    old = run('short_factors', [9, 9, '--p', '34b', '--emit'])
    assert pairs(new) == pairs(old)
    assert len(pairs(new)) == 4610
    validate(new)
    print(f'{count} end-boundary shards plus 4610-survivor control passed')


if __name__ == '__main__':
    main()
