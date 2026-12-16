"""Reconstruct the filter catalog, test the saved results, or rerun both searches."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
REC = BASE/'records'
GRID = [(2, 10, [5, 13, 17, 29, 37]), (11, 12, [5, 13, 17, 29, 37, 41]),
        (13, 14, [5, 13, 17, 29, 37, 41, 53]), (15, 16, [5, 13, 17, 29, 37, 41, 53, 61])]


def run(*args, out=None):
    subprocess.run([str(x) for x in args], check=True, cwd=BASE, stdout=out)


def tools(temp):
    cxx = os.environ.get('CXX', 'c++')
    for f in ('tree', 'audit/alternate'):
        run(cxx, '-std=c++17', '-O3', '-Wall', '-Wextra', f+'.cpp', '-o', temp/Path(f).name)


def check_records(temp, primary, pade, direct, complete):
    py = (sys.executable, '-B')
    words = temp/'rebuilt.jsonl'
    run(*py, 'languages.py', primary, '--write', words)
    assert words.read_bytes() == (REC/'words.jsonl').read_bytes()
    args = ['--complete'] if complete else []
    run(*py, 'audit/verify.py', primary, '--languages', words, *args,
        '--compare', direct, pade)
    # Regression: removal of a group containing no filters must be detected.
    damaged = temp/'missing.txt'
    lines = primary.read_text().splitlines(keepends=True)
    assert lines[-1].startswith('group 16 61 ') and lines[-1].endswith(' 0 0\n')
    damaged.write_text(''.join(lines[:-1]))
    for f, reason in [('languages.py', 'misordered degree'), ('audit/verify.py', 'grid mismatch')]:
        p = subprocess.run([*py, f, str(damaged)], cwd=BASE, capture_output=True, text=True)
        assert p.returncode and reason in p.stderr
    print('Both readers rejected the incomplete grid.', flush=True)


def check_auxiliary():
    py = (sys.executable, '-B')
    run(*py, 'audit/distance.py')
    run(*py, 'audit/series.py')
    run(*py, 'audit/lifting.py', REC/'words.jsonl')
    run(*py, 'audit/matrix_check.py', '--max-length', 8, '--languages', REC/'words.jsonl')
    run(*py, 'audit/split_check.py', '--languages', REC/'words.jsonl')


def groups(path):
    # Compare the unordered sets of independently generated field records.
    found = {}
    pending = []
    for line in path.read_text().splitlines():
        mode, d, p, *rest = line.split()
        if mode == 'filter':
            pending.append(tuple(map(int, rest)))
        else:
            assert mode in ('pade', 'direct') and (d,p) not in found
            assert len(pending) == int(rest[-1])
            found[d,p] = tuple(rest), sorted(pending)
            pending.clear()
    assert not pending
    return found


def replay(temp, small):
    tools(temp)
    primary, alt, direct = [temp/x for x in ('prefixes.txt', 'pade.txt', 'direct.txt')]
    with primary.open('xb') as first, alt.open('xb') as second:
        for low, high, primes in ([(2, 6, GRID[0][2])] if small else GRID):
            run(temp/'tree', low, high, *primes, out=first)
            run(temp/'alternate', 'pade', 0, low, high, *primes, out=second)
    ref = REC/'prefixes.txt'
    record = ref.read_bytes().splitlines(keepends=True)
    prefix = b''.join(x for x in record if not small or int(x.split()[1]) <= 6)
    assert primary.read_bytes() == prefix
    if small:
        run(sys.executable, '-B', 'audit/verify.py', primary, '--through', 6,
            '--complete', '--compare', alt)
        return
    with direct.open('xb') as out:
        run(temp/'alternate', 'direct', 0, 2, 8, 5, out=out)
        run(temp/'alternate', 'direct', 0, 2, 5, 13, 17, out=out)
    assert groups(REC/'direct.txt') == groups(direct)
    got = groups(alt)
    assert all(got[k] == row for k, row in groups(REC/'pade.txt').items())
    check_records(temp, primary, alt, direct, True)


def main():
    if not __debug__:
        raise ValueError('enable assertions')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--rerun', choices=('small', 'full'), help='compile C++17 and rerun the searches')
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as d:
        temp = Path(d)
        if args.rerun:
            replay(temp, args.rerun == 'small')
        else:
            check_records(temp, REC/'prefixes.txt', REC/'pade.txt', REC/'direct.txt', False)
            check_auxiliary()
    print('Verified', args.rerun or 'records and controls')


if __name__ == '__main__':
    main()
