"""Certify a census using F5 flattenings/Koszul maps and a checked paired locus.

Example: python3 eight_certify.py baseline48.json eight-dps.local.txt --label dps
All build products, per-subset witnesses, explicit survivors and summaries stay
in this problem folder. The --size option also supports later census sizes.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, lcm
import os
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed', type=Path)
    parser.add_argument('census', type=Path)
    parser.add_argument('--label', required=True)
    parser.add_argument('--size', type=int, default=8)
    parser.add_argument('--expected', type=int)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    seed = args.seed.resolve()
    census = args.census.resolve()
    terms = [[[Fraction(x) for x in row] for row in term]
             for term in json.loads(seed.read_text())]
    assert len(terms) == 48
    assert all(len(term) == 3 and all(len(row) == 16 for row in term) for term in terms)
    seen = set()
    for line in census.read_text().splitlines():
        subset = list(map(int, line.split()))
        assert len(subset) == args.size and subset == sorted(set(subset))
        assert all(0 <= x < 48 for x in subset)
        mask = sum(1 << x for x in subset)
        assert mask not in seen
        seen.add(mask)
    if args.expected is not None:
        assert len(seen) == args.expected
    entries = [str(args.size)]
    for term in terms:
        for row in term:
            denominator = lcm(*(x.denominator for x in row))
            primitive = [int(x * denominator) for x in row]
            divisor = gcd(*primitive)
            assert divisor
            primitive = [x // divisor for x in primitive]
            for original, integer in zip(row, primitive):
                mod5 = original.numerator * pow(original.denominator, -1, 5) % 5
                entries.append(f'{integer % 3} {mod5}')
    build = root / '.eight-certify-build'
    build.mkdir(exist_ok=True)
    executable = build / 'eight_koszul.local'
    compiler = os.environ.get('CXX', 'clang++')
    subprocess.run([compiler, '-O3', '-std=c++17', str(root / 'eight_koszul.cpp'),
                    '-o', str(executable)], check=True)
    stem = {8: 'eight', 9: 'nine', 10: 'ten'}.get(args.size, str(args.size))
    prefix = root / f'{stem}-{args.label}'
    certificates = prefix.with_name(prefix.name + '-certificates.local.txt')
    survivors = prefix.with_name(prefix.name + '-survivors.local.txt')
    result = subprocess.run([str(executable), str(census), str(certificates), str(survivors)],
                            input='\n'.join(entries) + '\n', text=True,
                            capture_output=True, check=True)
    summary = json.loads(result.stdout)
    assert summary['subsets'] == len(seen)
    summary.update(seed=str(seed.relative_to(root)), size=args.size,
                   seed_sha256=sha256(seed.read_bytes()).hexdigest(),
                   census_sha256=sha256(census.read_bytes()).hexdigest(),
                   checker_sha256=sha256((root / 'eight_koszul.cpp').read_bytes()).hexdigest(),
                   driver_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                   certificates_file=certificates.name, survivors_file=survivors.name,
                   certificates_sha256=sha256(certificates.read_bytes()).hexdigest(),
                   survivors_sha256=sha256(survivors.read_bytes()).hexdigest())
    transcript = prefix.with_name(prefix.name + '-certify.txt')
    transcript.write_text(result.stderr + json.dumps(summary, indent=2, sort_keys=True) + '\n')
    print(result.stderr, end='')
    print(json.dumps(summary, indent=2, sort_keys=True))
    print(f'Transcript: {transcript}')
    if summary['unresolved']:
        print(f'Explicit survivors: {survivors}')


if __name__ == '__main__':
    main()
