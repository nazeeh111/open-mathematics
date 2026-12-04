"""Run the order-54 exception check using the shared planar-graph verifier."""
from pathlib import Path
from runpy import run_path
import sys

if __name__ == '__main__':
    run = run_path(str(Path(__file__).with_name('order28-girth.py')))['run']
    run(Path(sys.argv[1]) if len(sys.argv) > 1 else None, primal_order=29)
