"""Replay the universal two-layer classification and the six-layer calculations.

Use --part library for just the two-layer theorem. For an independent
fresh replay use the default command without --state. A state file is
a local convenience. Its earlier completed checks are trusted on resume.
"""
import argparse
from contextlib import ExitStack
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from endings import catalogue, from_opening, reflect, require
from examples import checked, serialize
from six import DEPTHS, check_profiles, check_run, plan, verify_cases


HERE = Path(__file__).resolve().parent
BASE = HERE.parent
CXX = os.environ.get('CXX', 'c++')


def program(name, cleanup):
    fd, filename = tempfile.mkstemp(prefix='ending-'+name+'-')
    target = Path(filename)
    cleanup.callback(target.unlink, missing_ok=True)
    os.close(fd)
    subprocess.run([CXX, '-std=c++17', '-O3', HERE / (name+'.cpp'), '-o', target],
                   check=True)
    return target


def fingerprint(part, engines):
    files = ['replay.py', 'endings.py', 'examples.py', 'kernels.py',
             'six.py', 'openings.py', '../five/cases.py']
    if part != 'six':
        files.extend(['verify.cpp', 'counts.txt', 'placements.py', 'joint.py',
                      '../filters.py', '../projections.py', '../prefixes.txt'])
    if part != 'library':
        for engine in engines:
            files.extend([engine+'.cpp', engine+'.json'])
    files.extend(f'../networks/{n}.txt' for n in DEPTHS)
    h = sha256()
    for name in files:
        h.update(name.encode() + b'\0')
        h.update(sha256((HERE/name).read_bytes()).digest())
    return [1, part, engines, h.hexdigest()]


class Progress:
    def __init__(self, path, tag, jobs):
        self.path = path
        self.jobs = jobs
        self.index = self.old = 0
        if path is None:
            return
        if path.exists():
            lines = path.read_text(encoding='ascii').splitlines()
            require(lines and json.loads(lines[0]) == tag, 'incompatible checkpoint')
            require(lines[1:] == jobs[:len(lines)-1], 'invalid checkpoint sequence')
            require(path.read_bytes().endswith(b'\n'), 'truncated checkpoint')
            self.old = len(lines)-1
            print('Trusted local progress. Rechecking the last completed task.', flush=True)
        else:
            with path.open('x', encoding='ascii') as f:
                print(json.dumps(tag), file=f)

    def check(self, name, call, *args):
        require(name == self.jobs[self.index], 'unexpected task')
        self.index += 1
        if self.index < self.old:
            return
        call(*args)
        if self.path and self.index > self.old:
            with self.path.open('a', encoding='ascii') as f:
                print(name, file=f)


def rational():
    # Denominator and numerator of the generating function in the paper.
    q = [1, 1, 0, -2, -3, -4, -3, -2, 1, 3, 3, 2, 2, 1]
    p = [1, 2, 2, 0, -2, -3, -3, -3, -4, -4, -1, 2, 4, 4, 3, 3, 3, 1]
    a = [1]
    for n in range(1, 19):
        use = (p[n] if n < len(p) else 0)
        a.append(use - sum(c*a[n-j] for j, c in enumerate(q) if 0 < j <= n))
        require(a[n] == len(catalogue(n)), 'generating function')


def library_case(n, exe, counts):
    pairs = list(checked(n))
    bucket = [w for w, x in pairs]
    require(len(set(bucket)) == len(bucket), 'duplicate type')
    expected = counts[n]
    key = expected[-1].split()
    fixed = sum(w == reflect(w) for w in bucket)
    total = sum(len(x.image) for w, x in pairs)
    require([len(bucket), fixed, total] == list(map(int, [key[7], key[9], key[11]])),
            'type count, fixed points or total words')
    checked_rows = subprocess.run([exe, str(n)], input=serialize(pairs), text=True,
                                  stdout=subprocess.PIPE, check=True)
    require(checked_rows.stdout.splitlines() == expected, f'library at width {n}')
    print(f'Width {n} verified {len(bucket)} examples and their separating property',
          flush=True)


def cli_test():
    # The exercise uses the listed 11-layer network, including all its idles.
    n = 18
    data = (BASE/'networks/18.txt').read_text().splitlines()
    require(len(data) == 11, 'reference depth')
    require(from_opening(n, data[:8]) is None, 'unexpected two-layer completion')
    result = from_opening(n, data[:9])
    require(result is not None, 'lost two-layer completion')
    lines = data[:9] + [' '.join(f'{i+1},{j+1}' for i,j in r) for r in result]
    from six import truth_table, cases
    encoded = [cases.encode([tuple(int(t)-1 for t in p.split(',')) for p in line.split()], n)
               for line in lines]
    truth_table(n, encoded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part', choices=['all', 'library', 'six'], default='all')
    parser.add_argument('--engine', choices=['both', 'main', 'audit'], default='both')
    parser.add_argument('--state', type=Path, help='trust local checkpoints and repeat the last task')
    args = parser.parse_args()
    engines = ['main', 'audit'] if args.engine == 'both' else [args.engine]
    jobs, books, tests, counts = [], {}, {}, {}
    if args.part != 'six':
        rational()
        for line in (HERE/'counts.txt').read_text().splitlines():
            counts.setdefault(int(line.split()[1]), []).append(line)
        require(sorted(counts) == list(range(1, 19)), 'missing width')
        jobs.extend(f'width-{n}' for n in counts)
        jobs.extend(['opening', 'placements', 'joint'])
    if args.part != 'library':
        tests = plan()
        for name in engines:
            books[name] = json.loads((HERE/(name+'.json')).read_text(encoding='ascii'))
        verify_cases(tests, books)
        jobs.extend(tests)
    progress = Progress(args.state, fingerprint(args.part, engines), jobs)
    with ExitStack() as cleanup:
        if counts:
            exe = program('verify', cleanup)
            for n in counts:
                progress.check(f'width-{n}', library_case, n, exe, counts)
            progress.check('opening', cli_test)
            import placements
            import joint
            progress.check('placements', placements.check)
            progress.check('joint', joint.verify)
        if tests:
            programs = {e: program(e, cleanup) for e in engines}
            if 'main' in programs:
                check_profiles(programs['main'])
            seen = 0
            for name, case in tests.items():
                progress.check(name, check_run, name, case, books, programs)
                if name.isupper():
                    seen += 1
                    if seen % 10 == 0 or seen == 134:
                        print(f'Width 13 completed {seen} of 134 openings', flush=True)
            require(seen == 134, 'missing width-13 cases')
    require(progress.index == len(jobs), 'incomplete replay')
    print('All requested checks passed.', flush=True)


if __name__ == '__main__':
    main()
