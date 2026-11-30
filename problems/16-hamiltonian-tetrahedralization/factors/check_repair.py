"""Verify a path and check its exact change from a pulling tetrahedralization."""
import argparse
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent


def check(polytope, record):
    p = record['apex']
    old = {tuple(sorted((*f,p))) for f in polytope['facets'] if p not in f}
    assert all(len(t)==4 and len(set(t))==4 for t in old)
    used = set()
    new = set()
    for first,second in record['flipped_pairs']:
        a,b = tuple(sorted(first)),tuple(sorted(second))
        assert a!=b and {a,b}<=old and not ({a,b}&used)
        face = set(a)&set(b)
        tips = set(a)^set(b)
        assert len(face)==3 and len(tips)==2
        used.update((a,b))
        new.update(tuple(sorted(tips|set(edge))) for edge in combinations(face,2))
    path = record['cells_in_path_order']
    assert set(map(lambda cell:tuple(sorted(cell)),path)) == (old-used)|new
    stats = run_path(str(HERE.parent/'hard-search/verify.py'))['check'](
        polytope['vertices'], polytope['facets'], path)
    print(f"apex {p}: {len(old)} old cells, {len(used)//2} flips, "
          f"{stats['tetrahedra']} cells in the spanning path, "
          f"{stats['pairwise_intersections']} pair intersections checked")


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('polytope',type=Path,nargs='?',default=HERE.parent/'hard-instance/polytope.json')
    ap.add_argument('record',type=Path,nargs='?',default=HERE/'apex10.json')
    a=ap.parse_args()
    check(json.loads(a.polytope.read_text()),json.loads(a.record.read_text()))
