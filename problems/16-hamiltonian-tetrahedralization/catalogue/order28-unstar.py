"""Certify compatible cone paths after deleting one primal vertex at dual order 54."""
from collections import Counter
from itertools import pairwise
from pathlib import Path
from runpy import run_path
import json
import sys
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
expansion = run_path(str(HERE / 'order28-expand.py'))
girth = run_path(str(HERE / 'order28-girth.py'))
sys.path.insert(0, str(HERE))
from edge_budget import primal_facets


def ordered_link(faces, z):
    edges = {f - {z} for f in faces if z in f}
    rim = [min(frozenset.union(*edges))]
    while len(rim) < len(edges):
        rim.append(next(v for e in edges if rim[-1] in e for v in e if v not in rim))
    assert all(frozenset(pair) in edges for pair in pairwise(rim + rim[:1]))
    return rim



def cases():
    for record in json.loads((HERE/'order29-girth.json').read_text()):
        rotation = [tuple(girth['ALPHABET'].index(c) for c in row)
                    for row in record['rotation'].split()]
        triangles, n = primal_facets(rotation)
        faces = list(map(frozenset, triangles))
        assert n == 29 and len(faces) == 54
        for z in range(n):
            rim = ordered_link(faces, z)
            center = rim[0]
            fill = [(center, a, b) for a, b in pairwise(rim[1:])]
            result = [f for f in triangles if z not in f] + fill
            assert len(result) == 52 and len(set(map(frozenset, result))) == 52
            yield result, rim


def main():
    inputs = list(cases())
    counts = Counter()
    witness_count = 0
    with TemporaryDirectory() as work:
        scratch = Path(work)
        maps, solver, seeds = (scratch/name for name in ('maps.pc', 'solver', 'seeds'))
        with maps.open('wb') as output:
            output.write(b'>>planar_code<<')
            for triangles, rim in inputs:
                output.write(expansion['dual_rotation'](triangles))
        cpp = HERE.parent/'specialization/catalogue/multiface.cpp'
        subprocess.run(['c++','-std=c++17','-O3',cpp,'-o',solver], check=True)
        seeds.write_bytes(subprocess.check_output([solver,maps,'3']))
        records = iter(subprocess.check_output([solver,maps,'3',seeds],text=True).splitlines())
        for triangles, rim in inputs:
            apices = set()
            for record in records:
                if record == '0':
                    break
                apices.add(expansion['verify_path'](triangles, record))
                witness_count += 1
            else:
                raise ValueError('unterminated certificate')
            assert rim[0] in apices or apices.difference(rim)
            counts[len(rim)] += 1
        assert next(records, None) is None
    assert sum(counts.values()) == 406
    print('verified polygon deletions by size', dict(sorted(counts.items())))
    print('checked marked vertices', sum(counts.values()), 'face-deletion paths', witness_count)


if __name__ == '__main__':
    main()
