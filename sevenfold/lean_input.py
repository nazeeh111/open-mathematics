"""Encode the drawn sheet as disjoint runs parallel to (1,1).

The ranges given to Lean and the shifts of all six charts are regenerated
from the compact word. Only the standard library and sheet.py are needed.
"""
import json
from pathlib import Path
import sheet

BASE = Path(__file__).resolve().parent
TEMPLATE = BASE/'certificates'/'six-6802.json'


def data():
    path, charts = sheet.make(json.loads(TEMPLATE.read_text(encoding='ascii')))
    points = set(sheet.cells(path))
    dx = -min(x for x,y in points)
    dy = -min(y for x,y in points)
    runs = []
    for x,y in sorted(points):
        if (x-1, y-1) in points:
            continue
        k = 1
        while (x+k,y+k) in points:
            k += 1
        runs.append((x+dx,y+dy,k))
    if sum(k for x,y,k in runs)!=len(points):
        raise ValueError('run partition')
    return (dx,dy), runs, [(a,b,u+dx,v+dy) for a,b,u,v in charts]


def triple(seq):
    return '⟨'+','.join(map(str,seq))+'⟩'


def levels(runs):
    """Group by diagonal, and give each run its distance to the first run."""
    bands = [[] for _ in range(1+max(x-y+1 for x,y,k in runs))]
    sites = {}
    for i,(x,y,n) in enumerate(runs):
        d=x-y+1
        if d<0 or n<=0:
            raise ValueError('unexpected run')
        bands[d].append((y,i))
        for j in range(n):
            p=(x+j,y+j)
            if p in sites:
                raise ValueError('overlap between runs')
            sites[p]=i
    graph=[set() for _ in runs]
    for (x,y),i in sites.items():
        for q in [(x+1,y),(x,y+1)]:
            if q in sites:
                graph[i].add(sites[q])
                graph[sites[q]].add(i)
    todo=[0]
    rank={0:0}
    for i in todo:
        for j in sorted(graph[i]):
            if j not in rank:
                rank[j]=rank[i]+1
                todo.append(j)
    if len(rank)!=len(runs) or sum(map(len,graph))!=2*(len(runs)-1):
        raise ValueError('diagonal contact graph is not a tree')
    for band in bands:
        yield [(runs[i],rank[i]) for y,i in sorted(band)]


def generate():
    (dx,dy), runs, charts = data()
    code = f"""import Layers

/-! Finite, kernel-checked signed coverage for the 6,802-square sheet.
    The paper cells and all chart centers are translated by ({dx},{dy}).
    See lean_input.py for the lossless run encoding. Each run lists
    successive cells in the direction (1,1). Layers checks the tree
    of runs and both local contact conditions. The passage from this
    combinatorial criterion to disk topology is a separate argument. -/
namespace Nets.Certificate.Six
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def layers : Layout := [
"""
    out=[]
    for group in levels(runs):
        segs = ['⟨'+triple(r)+','+str(k)+'⟩' for r,k in group]
        out.append('  ['+', '.join(segs)+']')
    code+=',\n'.join(out)+']\n'
    code+="""
def paper := Segments layers

theorem graph : layers.flatten.length=238 ∧ links layers=237 ∧ DiskTest layers :=
  by decide +kernel

#print axioms graph
"""
    code+='\ntheorem area : count paper = 6802 := by decide +kernel\n\n'
    for i, row in enumerate(charts,1):
        a,b,_,_ = row
        r,s = sorted((a-1,b-1))
        code+=f"""/-- Chart for 1 × {r} × {s}. -/
def c{i} : Chart := {triple(row)}

theorem box{i} : covers c{i} paper :=
  certify c{i} paper (by rw [area]; decide) (by decide +kernel)

#print axioms box{i}
"""
    code+='\nend Nets.Certificate.Six\n'
    return code


if __name__=='__main__':
    print(generate(),end='')
