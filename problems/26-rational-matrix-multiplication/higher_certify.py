"""Bounded reproducible exterior-degree-three check of supplied core survivors."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed', type=Path)
    parser.add_argument('census', type=Path)
    parser.add_argument('--size', type=int, required=True)
    parser.add_argument('--label', required=True)
    parser.add_argument('--trials', type=int, default=24)
    args = parser.parse_args()
    assert 2 <= args.size <= 14
    root = Path(__file__).resolve().parent
    seed, census = args.seed.resolve(), args.census.resolve()
    data = json.loads(seed.read_text())
    assert len(data) == 48 and all(len(t) == 3 and all(len(v) == 16 for v in t) for t in data)
    masks = set()
    for line in census.read_text().splitlines():
        subset = list(map(int, line.split('#', 1)[0].split()))
        assert len(subset) == args.size and subset == sorted(set(subset))
        assert all(0 <= i < 48 for i in subset)
        mask = sum(1 << i for i in subset)
        assert mask not in masks
        masks.add(mask)
    payload = [str(args.size)]
    for term in data:
        for vector in term:
            for value in vector:
                x = Fraction(value)
                payload.append(f'0 {x.numerator * pow(x.denominator, -1, 5) % 5}')
    build = root / '.eight-certify-build'
    build.mkdir(exist_ok=True)
    executable = build / 'higher_koszul.local'
    subprocess.run([os.environ.get('CXX', 'clang++'), '-O3', '-std=c++17',
                    str(root / 'higher_koszul.cpp'), '-o', str(executable)], check=True)
    prefix = f'higher-{args.label}-p3'
    cert = root / f'{prefix}-certificates.local.txt'
    survivors = root / f'{prefix}-survivors.local.txt'
    result = subprocess.run([str(executable), str(census), str(cert), str(survivors), str(args.trials)],
                            input='\n'.join(payload) + '\n', text=True, capture_output=True, check=True)
    summary = json.loads(result.stdout)
    assert summary['subsets'] == len(masks)
    summary.update(size=args.size, seed=str(seed.relative_to(root)), census=census.name,
                   seed_sha256=sha256(seed.read_bytes()).hexdigest(),
                   census_sha256=sha256(census.read_bytes()).hexdigest(),
                   base_checker_sha256=sha256((root / 'eight_koszul.cpp').read_bytes()).hexdigest(),
                   helper_sha256=sha256((root / 'higher_koszul.cpp').read_bytes()).hexdigest(),
                   driver_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                   certificates_file=cert.name, certificates_sha256=sha256(cert.read_bytes()).hexdigest(),
                   survivors_file=survivors.name, survivors_sha256=sha256(survivors.read_bytes()).hexdigest())
    transcript = root / f'{prefix}-certify.txt'
    transcript.write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
    print(json.dumps(summary, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
