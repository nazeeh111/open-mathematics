"""Two wheel routings with identical opening turn, one prescribed perimeter impossible."""
from itertools import product
from pathlib import Path
import sys
from wheels import Row
from family import F, scale, plus, chord_value, integer, under, area
from regions import incidences, sides, reachable
from pentagons import add_all
import json


class Shifted(Row):
    def limit(self):
        pos,heights,_,depths=super().limit()
        u,v,z=5,6,self.h+1
        target=scale(F(1,2),plus(pos[u],pos[v]))
        pos[z]=plus(scale(F(1,8),pos[z]),scale(F(7,8),target))
        mid=sorted(self.patches)[1]
        rim=self.faces[mid]
        group=list(rim)+[z]
        tris=[tuple(group.index(v) for v in t) for t in self.patches[mid]]
        while not under(tris,[integer(pos[i]+(heights[i],)) for i in group]):
            heights[z]*=2
            assert heights[z]<2**500
        A,B,C=self.root
        g=[sum(chord_value(pos[a],pos[b],p) for a,b in self.rungs) for p in pos]
        g=[w-g[A]-s*(g[B]-g[A])-t*(g[C]-g[A]) for w,(s,t) in zip(g,pos)]
        return pos,heights,g,depths


def route(T,c):
    links=[[] for t in T]
    for (a,b),(i,j) in sorted(incidences(T).items()):
        if c[a]!=c[b]:
            links[i].append(j)
            links[j].append(i)
    todo={i for i,x in enumerate(links) if x}
    assert 0 in todo and all(len(x) in (0,2) for x in links)
    loops=[]
    while todo:
        start=min(todo)
        line=[]
        p,v=-1,start
        while v in todo:
            todo.remove(v)
            line.append(v)
            n=next(w for w in links[v] if w!=p)
            p,v=v,n
        assert v==start
        loops.append(line)
    return loops


def main():
    row=Shifted([(1,2)])
    Z,q,free=row.realize()
    T=row.T
    assert row.h==17 and len(Z)==21 and row.root==(0,8,13)
    w=T.index((5,6,18))
    assert not (sides(T[w])&free)
    assert all(area(q[u],q[v],q[18])*area(q[u],q[v],q[j])>0
               for j,u,v in [(5,6,12),(6,5,10)])
    blocked={i for i,t in enumerate(T) if not (sides(t)&free)}
    prescribed=list(map(int,'11001111000101010'))
    alternate=[0]*row.h
    for i in [0,2,7,10,11,12,13,14,15]:
        alternate[i]=1
    for base in [prescribed,alternate]:
        assert [base[v] for v in row.root]==[1,0,1]
    assert [prescribed[v] for v in (5,6,10,11,12)]==[1,1,0,1,0]
    print('sites',row.h+3,'opening',row.root,'blocked',sorted(blocked),'target',T[w],w)
    # Follow each active middle link outside this pentagon.
    middle=sorted(row.patches)[1]
    lookup={j:[a for a in sorted(sides(f)) if prescribed[a[0]]!=prescribed[a[1]]]
            for j,f in enumerate(row.faces)}
    assert all(len(edges)==2 for j,edges in lookup.items() if j!=middle)
    first_wheel,middle,last_wheel=sorted(row.patches)
    assert set(lookup[first_wheel])=={(1,2),(1,16)}
    assert set(lookup[last_wheel])=={(6,10),(7,9)}
    assert row.patches[last_wheel]==[(6,7,19),(7,9,19),(9,10,19),(10,6,19)]
    assert (10,19) in free
    exterior=set()
    for first in lookup[middle]:
        v,e=middle,first
        while True:
            v=sum(row.inc[e])-v
            if v==middle:
                break
            e,=set(lookup[v])-{e}
        exterior.add(frozenset((first,e)))
    assert exterior=={frozenset(((5,12),(6,10))),frozenset(((10,11),(11,12)))}
    counts=[]
    records=[]
    for base in (prescribed,alternate):
        edges={(a,b) for face in row.faces for a in face for b in face if a!=b}
        assert all(reachable({v for v in range(row.h) if base[v]==k},edges) for k in (0,1))
        assert all(len({base[v] for v in t})==2 for t in row.X+row.plain)
        assert all(len({base[v] for v in row.faces[i]})==2 for i in row.patches)
        valid=covered=0
        for inner in product((0,1),repeat=3):
            loops=route(T,base+list(inner))
            records.append({'perimeter':base,'inner':inner,'circuits':loops})
            if len(loops)!=1:
                continue
            seq=loops[0]
            valid+=1
            if base is prescribed:
                assert w not in seq
            if blocked<=set(seq):
                order=[T[k] for k in seq]
                count,owners=add_all(T,Z,order,row.ex)
                assert owners==1 and count in (37,39)
                print('successive additions',inner,count,owners)
                records[-1]['tested_cells']=count
                covered+=1
        counts.append((valid,covered))
    print('counts',counts)
    assert counts==[(4,0),(4,2)]
    assert sorted(q['tested_cells'] for q in records if 'tested_cells' in q)==[37,39]
    packet={'sites':Z,'triangles':T,'free':sorted(free),'blocked':sorted(blocked),
            'target':w,'records':records}
    output=Path(__file__).with_name('angular-witness.json')
    # Compare all coordinates, contacts and circuits to the exact witness.
    normalized=json.loads(json.dumps(packet))
    if '--write' in sys.argv:
        output.write_text(json.dumps(normalized,indent=1)+'\n')
    assert json.loads(output.read_text())==normalized


if __name__=='__main__':
    assert __debug__
    main()
