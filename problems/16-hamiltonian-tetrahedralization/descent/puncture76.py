"""Find one-hole pulling paths with an interior four-sector corner on the 76-vertex type."""
from collections import Counter
from itertools import pairwise
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parents[1]
example = run_path(str(root/'gluing/shared-seams.py'))
from deletion84 import find_path


def main():
    faces, patches, _ = example['build']()
    degree = Counter(v for f in faces for v in f)
    totals = Counter()
    for apex in range(4,76):
        rim = set().union(*(f for f in faces if apex in f))
        disk = {f for f in faces if apex not in f}
        for f in sorted(disk,key=sorted):
            usable = [v for v in f if v not in rim and degree[v]==4]
            if not usable:
                continue
            patch = next(p for p in patches if f in p)
            # Omitting f in the apex's own patch leaves three intact endpoint demands.
            if apex in set().union(*patch):
                continue
            groups = [sorted(p-{f},key=sorted) for p in patches]
            order = find_path(groups,patches,apex)
            if not order:
                continue
            assert len(order)==len(set(order)) and set(order)==disk-{f}
            assert all(len(x&y)==2 for x,y in pairwise(order))
            inside = [i for i,g in enumerate(order) if g in patch]
            assert inside == list(range(min(inside),max(inside)+1))
            assert len(inside)==36 and 0 < min(inside) and max(inside)<len(order)-1
            totals[apex]+=1
            if apex==8 and f==frozenset((1,40,44)):
                assert usable==[44] and len(order)==143
                print('Apex 8, omitted face 1-40-44, four-sector corner 44: 143-cell path.')
    assert sorted(totals.values())==[30,32,34,34]+[36]*12
    print(f'{sum(totals.values())} verified apex/omitted-face pairs on {len(totals)} apices.')


if __name__=='__main__':
    main()
