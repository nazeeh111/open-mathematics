"""Regenerate the two parity pictures in Figure 1 of the article."""
from pathlib import Path
from itertools import groupby
from random import Random
import verify as V
import sys

def render():
    words=V.shifts(V.sequence(45,V.A))+V.shifts(V.sequence(45,V.B))
    # Use distances here to obtain overlaps, independently of the
    # direct intersections used in verify.py.
    colors=[[(22-(a^b).bit_count()//2)%2 for b in words]for a in words]
    assert all(sum(row)==42 for row in colors)
    labels=list(range(90))
    shuffled=labels.copy()
    Random(333).shuffle(shuffled)
    def panel(indices,split):
        out=['\\vbox{\\offinterlineskip']
        for i,t in enumerate(indices):
            if split and i==45:out.append('\\vskip2pt')
            groups=[indices[:45],indices[45:]]if split else [indices]
            pieces=[]
            for g in groups:
                line=''.join(('\\oddcell' if k else '\\evencell')+'{'+str(len(list(z)))+'}'
                             for k,z in groupby(colors[t][j]for j in g))
                pieces.append(line)
            out.append('\\hbox{'+'\\hskip2pt'.join(pieces)+'}')
        return '\n'.join(out+['}'])
    return (panel(shuffled,False)+'%\n\\hskip18pt\n'+panel(labels,True)+'%\n')

if __name__=='__main__':
    p=Path(__file__).resolve().parent.parent/'parity.tex'
    s=render()
    if '--create' in sys.argv and not p.exists():p.write_text(s)
    assert p.read_text()==s
    print('Both 90 by 90 parity tables agree with the distances.')
