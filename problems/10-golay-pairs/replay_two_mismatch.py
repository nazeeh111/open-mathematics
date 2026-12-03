"""Rebuild disjoint displacement ranges and compare a complete published receipt."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys

from two_mismatch_range import audit

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('receipt', type=Path)
p.add_argument('binary', type=Path)
p.add_argument('--jobs', type=int, default=1)
args = p.parse_args()
manifest = json.loads(args.receipt.read_bytes())
work = here / '.fold-run' / 'two-mismatch-replay'
work.mkdir(parents=True, exist_ok=True)


def replay(task):
    half, begin, end = task
    raw = subprocess.check_output([sys.executable, here/'two_mismatch_scan.py', str(half),
                                   args.binary.resolve(), '--fresh', '--begin', str(begin),
                                   '--end', str(end)])
    (work/f'{half}-{begin}-{end}.json').write_bytes(raw)


tasks = [(half, begin, end) for half, row in manifest['results'].items()
         for begin, end, _, _ in row['ranges']]
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    list(pool.map(replay, tasks))
actual = audit(manifest['maximum_odd_half'], work)
if json.loads(json.dumps(actual)) != manifest:
    raise SystemExit('published and regenerated ranges differ')
print('Verified every displacement and aggregate in', args.receipt)
