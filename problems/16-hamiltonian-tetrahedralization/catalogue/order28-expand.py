"""Check every degree-four edge expansion of the 126 pinned order-50 exceptions."""
from collections import defaultdict
from hashlib import sha256
from itertools import pairwise
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
source = run_path(str(HERE/'order27-paths.py'))
primal_facets = run_path(str(HERE/'edge_budget.py'))['primal_facets']
HEADER = source['HEADER']


def expansions(data, double=False):
    if (sha256(data).hexdigest() != source['DIGEST'] or not data.startswith(HEADER)
            or len(data) != len(HEADER) + 126 * 201):
        raise ValueError('expected pinned order-50 file')
    for i in range(126):
        start = len(HEADER) + 201*i
        assert data[start] == 50
        rows = [data[start+1+4*j:start+5+4*j] for j in range(50)]
        assert all(row[-1] == 0 for row in rows)
        triangles,n = primal_facets([[v-1 for v in row[:3]] for row in rows])
        owners = defaultdict(list)
        for j,tri in enumerate(triangles):
            for a,c in pairwise(tri + tri[:1]):
                owners[tuple(sorted((a,c)))].append(j)
        assert n == 27 and len(owners) == 75
        for (a,c),(f,g) in sorted(owners.items()):
            b, = set(triangles[f])-{a,c}
            d, = set(triangles[g])-{a,c}
            assert b != d
            result = [t for j,t in enumerate(triangles) if j not in (f,g)]
            if double:
                # Choose either opposite pair of rim vertices as endpoints
                # shared by the two adjacent inserted degree-four vertices.
                for u,A,v,B in ((a,b,c,d),(b,c,d,a)):
                    x,y = n,n+1
                    yield result + [(x,u,A),(x,A,v),(x,y,v),(y,v,B),(y,B,u),(x,y,u)]
            else:
                yield result + [(a,b,n),(b,c,n),(c,d,n),(d,a,n)]


def dual_rotation(triangles):
    # Orient the triangles consistently across each abstract edge.
    sides = defaultdict(list)
    for j,t in enumerate(triangles):
        for a,b in pairwise(t+t[:1]):
            sides[tuple(sorted((a,b)))].append((j,a<b))
    adj = [[] for t in triangles]
    for (u,c),(v,d) in sides.values():
        adj[u].append((v,c==d))
        adj[v].append((u,c==d))
    flip = {0:False}
    queue = [0]
    for u in queue:
        for v,same in adj[u]:
            orientation = flip[u]^same
            if v not in flip:
                flip[v] = orientation
                queue.append(v)
            assert flip[v] == orientation
    buf = bytearray([len(triangles)])
    for j,t in enumerate(triangles):
        row = []
        for a,b in pairwise(t+t[:1]):
            k, = [v for v,_ in sides[tuple(sorted((a,b)))] if v != j]
            row.append(k+1)
        buf.extend(row[::-1] if flip[j] else row)
        buf.append(0)
    return buf


def verify_path(triangles, line):
    n,k,*ids = map(int,line.split())
    assert n == len(triangles) and sorted(ids)==list(range(1,n+1)) and 3<=k<n
    sets = list(map(frozenset,triangles))
    apex, = frozenset.intersection(*(sets[j-1] for j in ids[:k]))
    route = [sets[j-1] for j in ids[k:]]
    assert set(route)=={f for f in sets if apex not in f}
    assert all(len(s&t)==2 for s,t in pairwise(route))
    return apex


def run(path, fan_cover, double=False):
    vertex_count = 29 if double else 28
    expected = 18900 if double else 9450
    data = path.read_bytes()
    with TemporaryDirectory() as tmp:
        graph_file = Path(tmp)/'expanded.pc'
        with graph_file.open('wb') as out:
            out.write(HEADER)
            for triangles in expansions(data,double):
                out.write(dual_rotation(triangles))
        solver = Path(tmp)/'solver'
        cpp = source['TOOLS']/'multiface.cpp' if fan_cover else HERE/'face_paths.cpp'
        subprocess.run(['c++','-std=c++17','-O3',cpp,'-o',solver],check=True)
        cmd = [solver,graph_file]
        if fan_cover:
            seed_file = Path(tmp)/'seeds'
            with seed_file.open('w') as out:
                subprocess.run([*cmd,'3'],stdout=out,check=True)
            cmd += ['3',seed_file]
        count = witnesses = 0
        with (Path(tmp)/'paths').open('w+') as certs:
            subprocess.run(cmd,text=True,stdout=certs,check=True)
            certs.seek(0)
            for triangles in expansions(data,double):
                if fan_cover:
                    good = set()
                    for line in certs:
                        if line.strip() == '0':
                            break
                        apex = verify_path(triangles,line)
                        assert apex not in good
                        good.add(apex)
                        witnesses += 1
                    else:
                        raise ValueError('missing expansion terminator')
                    for center in range(vertex_count):
                        adjacent = set().union(*(set(f) for f in triangles if center in f))-{center}
                        assert good - adjacent, (count,center)
                else:
                    verify_path(triangles,next(certs))
                    witnesses += 1
                count += 1
            assert next(certs,None) is None and count==expected
        print('verified',witnesses,'paths on',count,'edge expansions from 126 graphs')
        if fan_cover:
            print('covered',count*vertex_count,'expansion and fan-center pairs')


if __name__=='__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('--fan-cover',action='store_true')
    parser.add_argument('--double',action='store_true',help='insert two adjacent degree-four vertices')
    args = parser.parse_args()
    run(args.source,args.fan_cover,args.double)
