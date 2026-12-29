"""Match the printed coordinates, cases and arithmetic to the checked plans."""
from pathlib import Path
import re
import interleaved_layers as core
import interleaved_cuts as cuts
if not __debug__:
    raise RuntimeError('enable assertions')
tex=Path(__file__).with_name('interleaved-layers.tex').read_text()
assert all(line.rstrip()==line for line in tex.splitlines())
assert tex.rstrip()+'\n'==tex
# The threshold table uses height 16 and both dimensions are recorded per grid.
def region(before,after):
    return tex.split(before,1)[1].split(after,1)[0]
table=region(r'\label{tab:threshold}',r'\end{table}')
blocks={}
for line in table.splitlines():
    if r'\mathrm ' not in line:
        continue
    t,typ,body=line.split('&')
    if t:
        key=int(t)
        blocks[key]=[]
    v=int(r'\mathrm V' in typ)
    data=re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',body)
    assert data
    blocks[key].extend((v,*map(int,row)) for row in data)
assert set(blocks)==set(cuts.BLOCKS)
assert all(tuple(rows)==cuts.BLOCKS[t] for t,rows in blocks.items())
assert len(blocks)==9
print('All nine printed thresholds,',sum(map(len,blocks.values())),'grid tuples match.')
# Read all four figures containing tile boxes in their literal coordinate systems.
def parse(line):
    return [(int(v=='v'),*map(int,vals)) for v,*vals in re.findall(
            r'\\([hv])grid\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}',line)]
def cells(grids,W,H):
    counts=[0,0]
    seen=set()
    for v,x,y,w,h,c,r in grids:
        counts[v]+=c*r
        for i in range(x,x+w*c):
            for j in range(y,y+h*r):
                assert 0<=i<W and 0<=j<H and (i,j) not in seen
                seen.add((i,j))
    return tuple(counts)
figures=tex.split(r'\begin{figure}')[1:]
assert len(figures)==7
figures=[f.split(r'\end{figure}')[0] for f in figures]
assert cells(parse(figures[0]),66,32)==(10,12)
for num,counts,W,H in [(4,[(23,4),(22,5)],20,14),(5,[(11,14),(12,14)],35,28)]:
    for scope,expected in zip(figures[num].split(r'\begin{scope}')[1:],counts,strict=True):
        assert cells(parse(scope),W,H)==expected
fig7=parse(figures[6])
assert cells(fig7,105,16)==(52,29)
assert [(v,x,y,c,r) for v,x,y,w,h,c,r in fig7]==blocks[8]
assert [(v,x,y,c,r) for v,x,y,w,h,c,r in parse(figures[5].split(r'\begin{scope}')[2])]==[
       (v,x,7*y//4,c,r) for v,x,y,c,r in blocks[7]]
print('All packing figures agree with the stated counts, unit bounds and separation.')
assert core._minimum(6,14,3,2,1,7)==(9,3)
assert [core._levels(6,14,n,7,2)[0] for n in [3,4]]==[4,4]
assert core.maximum(42,24,3,7,7)==39
assert core._levels(13,18,3,38,12)==(28,((15,1),(12,1),(11,1)))
assert core.maximum(20,14,2,5,5)==22
assert core.maximum(66,32,8,11,12)==10 and cuts.opening(2,12).guillotine.horizontal==9
assert cuts.middle(1,14).unrestricted.horizontal==12
assert cuts.middle(1,14).guillotine.horizontal==11
assert cuts.middle(3,29).unrestricted.horizontal==52
assert cuts.middle(3,29).guillotine.horizontal==51
try:
    core.maximum(40,21,4,5,7)
    raise AssertionError('out-of-scope example accepted')
except NotImplementedError:
    pass
print('Fixed and variable cap examples, parity counts and scope example agree.')
