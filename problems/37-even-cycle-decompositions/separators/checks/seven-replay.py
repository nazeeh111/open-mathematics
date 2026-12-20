"""Check the printed transition words and all interior and attachment choices."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import sys

def need(ok):
    if not ok:
        raise ValueError("bad seven-vertex witness")

U=range(7)
edges=list(combinations(U,2))
def code(E):
    return sum(1<<edges.index((min(u,v),max(u,v))) for u,v in E)
def bipartite(remove):
    return {(v,w) for v in range(4) for w in range(4,7)}-set(remove)
shapes={
    'A': bipartite([(2,4),(3,4)]),
    'B': bipartite([(2,5),(3,4)]),
    'C': {(min(u,v),max(u,v)) for u,v in [(0,3),(3,5),(5,1),(1,4),(4,0),
                         (2,4),(2,5),(6,1),(6,0),(2,6)]},
}
def interiors():
    seen=set()
    for E in shapes.values():
        orbit={code([(p[u],p[v]) for u,v in E]) for p in permutations(U)}
        need(not (seen&orbit))
        seen |= orbit
    count=0
    for C in combinations(edges,10):
        nei=[0]*7
        for u,v in C:
            if nei[u]&nei[v]:
                break
            nei[u]|=1<<v;nei[v]|=1<<u
        else:
            if all(2<=k.bit_count()<=4 for k in nei):
                need(code(C) in seen)
                count+=1
    need(count==len(seen))
    return count

def required():
    for name,E in shapes.items():
        nonedges=sorted(set(edges)-E)
        for W in combinations_with_replacement(nonedges,4):
            C=Counter(x for e in list(E)+list(W) for x in e)
            if all(C[v]==4 for v in U):
                yield (name,''.join(map(str,sum(W,())))),sorted(E)+[(u,k) for k,p in enumerate(W,7) for u in p]

def verify(E,word,a,b):
    groups=[{f} for f in E]
    def unite(x,y):
        l=next(k for k in groups if x in k)
        r=next(k for k in groups if y in k)
        if l is not r:
            groups.remove(r)
            l.update(r)
    for v in range(1+max(max(edge) for edge in E)):
        if v in (a,b):continue
        row=sorted((e for e in E if v in e),key=sum)
        if v<7:
            word,digit=divmod(word,3)
            z=row.pop(digit+1)
            unite(z,row.pop(0))
        need(len(row)==2)
        unite(*row)
    need(word==0)
    paths=0
    extra=[]
    parity=set()
    for piece in groups:
        D=Counter(x for e in piece for x in e)
        if a in D or b in D:
            need(D[a]==D[b]==1 and all(D[v]==2 for v in D if v not in (a,b)))
            extra.extend(v for v in D if v>=7 and v not in (a,b))
            parity.add(len(piece)%2)
            paths+=1
        else:
            need(len(piece)%2==0 and all(d==2 for d in D.values()))
    need(paths==2 and len(parity)==1+len(E)%2)
    if len(E)%2: return extra,None
    return extra,parity.pop()


def paired_shortcuts(path):
    # Positions in the table are the unordered ends of the cross closure
    # followed by the two internal attachments. Compare with all pairings
    # of the deficit multiset, permitting the stated permutations.
    old={(i,j) for i in range(3) for j in range(3,7)}-{(0,3)}
    relabel=[(0,1,2,3)+p for p in permutations((4,5,6))]
    def signature(a,b,c):
        def reorder(p):
            x,y,z=[tuple(sorted((p[i],p[j]))) for i,j in (a,b,c)]
            return (x,*sorted([y,z]))
        return min(map(reorder,relabel))
    expected=set()
    for row in permutations((0,3,3,4,5,6)):
        q=[tuple(sorted(row[k:k+2])) for k in (0,2,4)]
        if all(x<y and (x,y) not in old for x,y in q) and len(set(q))==3:
            expected.add(signature(*q))
    want=Path(path).read_text().split(r'\label{lem:jdouble}',1)[1].split(
        r'7&8&9&78&79\\\hline',1)[1].split(r'\end{array}',1)[0]
    for line in want.strip().splitlines():
        h=line.strip()
        need(h.endswith(r'\\'))
        x,y,z,u,v=h[:-2].split('&')
        p=[tuple(map(int,k)) for k in (x,y,z)]
        expected.remove(signature(*p))
        E=sorted(old)+[(w,k) for k,f in enumerate(p,7) for w in f]
        need(verify(E,int(u),7,8)==([],None))
        need(verify(E,int(v),7,9)[1] is None)
    need(not expected)
    print("Checked all distinguished pairs on two joined seven-sets")

def main(path):
    count=interiors()
    table=dict(required())
    n=0
    need(len(table)==17)
    for line in Path(path).read_text().splitlines():
        need(line.endswith(r'\\'))
        h,k,*vals=(x.strip() for x in line[:-2].split('&'))
        E=table.pop((h,k))
        need(len(vals)==6)
        for w,(a,b) in zip(vals,combinations(range(7,11),2)):
            offers=[verify(E,int(word),a,b) for word in w.split('/')]
            n+=len(offers)
            if len(offers)==1:
                need(not offers[0][0])
            else:
                need(len(offers)==2 and offers[0][0]==offers[1][0] and len(offers[0][0])==1)
                need([p for _,p in offers]==[0,1])
    need(not table)
    print(count,"labelled interiors, 17 lists, 102 pairs,",n,"accepted routings")

if __name__=='__main__':
    main(sys.argv[1])
    if len(sys.argv)>2:paired_shortcuts(sys.argv[2])
