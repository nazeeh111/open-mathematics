"""Enlarge the 84-point example without creating any successful pulling apex."""
import argparse
from fractions import Fraction
from math import lcm
from pathlib import Path
from runpy import run_path
import json
import sys
import sys

root = Path(__file__).resolve().parents[1]
host = frozenset([0,1,5])
apex = 30


def prepare(n, deletion):
    assert n >= 87 and deletion in (6,10)
    data = json.loads((root/'hard-instance/polytope.json').read_text())
    facets = list(map(frozenset,data['facets']))
    assert facets[0] == host
    suffix = '' if deletion == 6 else '-degree4'
    cert = json.loads((root/f'degree4/deletion84{suffix}-witness.json').read_text())
    assert cert['deleted'] == deletion and cert['apex'] == apex
    small = {f for f in facets if deletion not in f} | set(map(frozenset,cert['new_facets']))
    small_path = [frozenset(t)|{apex} for t in cert['path']]
    flip = run_path(str(root/'factors/midpoint_flip.py'))
    ids = {f:i for i,f in enumerate(facets)}
    walk = json.loads((root/'simple/one_steiner84.json').read_text())['face_walk']
    rotated = [ids[frozenset(map(flip['rotate'],facets[i]))] for i in walk]
    repair = flip['repair'](data['vertices'],facets,apex,rotated)
    assert (repair['host'],repair['leaf']) == (31,37)
    positive = list(map(frozenset,repair['cells_in_path_order']))
    s = n-83
    rim = list(range(84,n))+[1,5]
    S = rim.pop(0)
    # The north pole 0 and the edge 1,5 form the glued facet.
    rim = rim[-2:] + rim[:-2]
    assert len(rim) == s and rim[:2] == [1,5]
    top = [frozenset((0,rim[i],rim[(i+1)%s])) for i in range(s)]
    bottom = [frozenset((S,rim[i],rim[(i+1)%s])) for i in range(s)]
    cap = set(top+bottom)
    assert top[0] == host
    def grow(path):
        j = path.index(host|{apex})
        edges = [(path[k]&host) for k in (j-1,j+1) if 0 <= k < len(path)]
        owners = [{f for f in cap-{host} if e <= f}.pop() for e in edges]
        if len(owners)==1:
            owners.append(next(f for f in (bottom[0],top[1],top[-1]) if f!=owners[0]))
            if j == 0:
                owners.reverse()
        for h in (0,1,s-1):
            seq = [top[(h-i)%s] for i in range(s)] + [bottom[(h+1+i)%s] for i in range(s)]
            k = seq.index(host)
            segment = seq[k+1:]+seq[:k]
            if segment[0] == owners[1]:
                segment.reverse()
            if [segment[0],segment[-1]] == owners:
                result = path[:j]+[f|{apex} for f in segment]+path[j+1:]
                assert len(set(result)) == len(result)
                assert all(len(a&b)==3 for a,b in zip(result,result[1:]))
                return result
        raise AssertionError("missing prism traversal")
    new_small = (small|cap)-{host}
    new_big = (set(facets)|cap)-{host}
    small_order = grow(small_path)
    assert set(small_order) == {f|{apex} for f in new_small if apex not in f}
    big_path = grow(positive)
    big_cone = {f|{apex} for f in new_big if apex not in f}
    assert len(big_cone-set(big_path))==2 and len(set(big_path)-big_cone)==3
    print(f'{n} vertices, deletion {deletion}, {len(small_order)} cells before insertion, '
          f'{len(big_path)} cells after one flip',file=sys.stderr)
    return data,small,rim,S,cap,new_small,new_big


def coords(n,deletion):
    data,small,rim,S,cap,new_small,new_big = prepare(n,deletion)
    s = len(rim)
    pts = {j:(s*i,s*i*i,0) for i,j in enumerate(rim)}
    center = [sum(range(s)),sum(i*i for i in range(s))]
    pts[0],pts[S] = (*center,s),(*center,-s)
    glue = run_path(str(root/'degree4/pentagon_search/chains.py'))
    key = lambda i:'x' if i==deletion else str(i)
    def relabel(fs):
        return {frozenset(map(key,f)) for f in fs}
    start = {key(i):p for i,p in enumerate(data['vertices'])}
    both,faces,names = glue['join'](start,relabel(small),relabel(data['facets']),
                                   list(map(key,[0,1,5])),{key(i):p for i,p in pts.items()},
                                   (relabel(cap),relabel(cap)),list(map(key,[0,1,5])),'b')
    ordered = [both[names.get(key(i),key(i))] for i in range(n)]
    assert faces == [set(frozenset(names.get(key(i),key(i)) for i in f) for f in fs)
                     for fs in (new_small,new_big)]
    # Make every quadruple noncoplanar without changing any strict determinant.
    den = lcm(*(Fraction(c).denominator for p in ordered for c in p))
    ints = [[int(c*den) for c in p] for p in ordered]
    bound = max(abs(c) for p in ints for c in p)+n**3+1
    factor = 1000*bound**3
    return [[factor*c+(i+1)**(j+1) for j,c in enumerate(p)] for i,p in enumerate(ints)]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('vertices',nargs='?',type=int,default=87)
    parser.add_argument('--deletion',choices=(6,10),type=int,default=6)
    parser.add_argument('--json',action='store_true',help='print general-position integer coordinates')
    args = parser.parse_args()
    if args.json:
        print(json.dumps(coords(args.vertices,args.deletion)))
    else:
        prepare(args.vertices,args.deletion)
