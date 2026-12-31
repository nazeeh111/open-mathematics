"""Exercise the Lean crossing predicate and actual neighbor rank on physical instances."""
from pathlib import Path
from collections import Counter
from itertools import pairwise
from random import Random
import subprocess,hashlib
root=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("run with assertions enabled")
from run_examples import dense,pattern,layout,lists,coords,select
import run_packets as reader

stats=Counter()
lines=[]
oracle=[]
rng=Random(357)

def test(P,boxes):
    original=P.panels(boxes)
    assert sum(x.count for x in original)==P.N
    keep=select(P,boxes)
    public=set(keep)
    marks=reader.select(P,boxes)
    expected_marks=[reader.rectangle(P,z) for z in keep]
    assert Counter(expected_marks)==Counter(marks)
    assert Counter(reader._targets(P,marks))==Counter(boxes)
    G=coords(P,boxes)
    runs=[[],[]]
    for axis,rect,hits in lists(P,boxes):
        indices=[i for i,j in enumerate(hits) if boxes[j] in public]
        assert indices[0]==0 and indices[-1]==len(hits)-1
        for lo,hi in pairwise(indices):
            if hi<=lo+1:continue
            seq=hits[lo:hi+1]
            code=[]
            for j in (seq[0],seq[-1]):
                a,b=G[j][axis]
                left=max(a,rect[axis][0]);right=min(b,rect[axis][1])
                assert left<right
                stats['clipped endpoint slots']+=int((a,b)!=(left,right))
                code.append(' '.join(map(str,(*G[j][0],*G[j][1]))))
            runs[axis].append((seq[1:-1],','.join(code)))
    cols,rows=runs
    if not rows and not cols:
        stats['no runs']+=1
        return
    assert rows and cols and max(len(cols),len(rows))<=len(keep)
    case=len(lines)
    lines.append('|'.join(';'.join(code for seq,code in rr) for rr in (rows,cols)))
    unseen={i for i,b in enumerate(boxes) if b not in public}
    for i,(row,_) in enumerate(rows):
        for j,(col,_) in enumerate(cols):
            stats['pairs']+=1
            links=set(row).intersection(col)
            assert len(links)<=1
            if links:
                idx,=links
                unseen.remove(idx)
                x,y,u,v=P.span(boxes[idx])
                oracle.append((case,i,j,len(row),len(col),row.index(idx),col.index(idx),x,y,u-x,v-y))
                stats['crossings']+=1
    assert not unseen
    stats['layouts']+=1
    stats['retained']+=len(keep)
    stats['runs']+=len(cols)+len(rows)
    stats['physical panels']+=len(original)
    stats['positive' if P.small==1 else 'negative']+=1

for r,s in [(3,3),(4,5),(5,7),(6,6),(9,11)]:
    for sign in (-1,1):
        for nonunit in (False,True):test(*dense(r,s,sign,nonunit))
for case in range(12):
    p=pattern(4+rng.randrange(2),4+rng.randrange(2))
    weights=[1]*len(p)
    for _ in range(3):weights[rng.randrange(len(p))]=2+rng.randrange(4)
    size=sum(weights)
    xs=[rng.randrange(3*size-2) for _ in range(4)]
    ys=[rng.randrange(4*size-3) for _ in range(4)]
    test(*layout(p,(-1)**case,True,xs,ys,weights))

source='\n'.join(lines)+'\n'
print('actual packet layouts',dict(stats),flush=True)
print('stdin sha256',hashlib.sha256(source.encode()).hexdigest(),flush=True)
obj=subprocess.run(['lake','env','lean','-j1','-DwarningAsError=true','--run','CrossingReplay.lean'],cwd=root/'lean',input=source,text=True,capture_output=True)
if obj.returncode:raise RuntimeError((obj.stdout[:1600],obj.stderr[:1600]))
answer=[tuple(map(int,r.split())) for r in obj.stdout.splitlines()]
assert len(answer)==len(oracle)
assert answer==oracle, next((a,b) for a,b in zip(answer,oracle) if a!=b)
assert stats['clipped endpoint slots']>0
print('PASS',len(answer),'Lean incidences, degrees, both ranks, coordinates and dimensions')
print('Lean stdout sha256',hashlib.sha256(obj.stdout.encode()).hexdigest())
