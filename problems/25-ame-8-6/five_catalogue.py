"""Read the length-eight ternary graph representatives; audit their low Weyls."""
import bz2
from collections import Counter
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import sys

SITES=range(8)
SETS=tuple(combinations(SITES,4))


def read_records(archive):
    # The sorted archive has all length-eight rows in its first bzip2 blocks.
    with Path(archive).open('rb') as f:
        data=bz2.BZ2Decompressor().decompress(f.read(524288))
    lines=[line for line in data.splitlines() if line.startswith(b'8\t')]
    assert len(lines)==817
    digest=sha256(b'\n'.join(lines)+b'\n').hexdigest()
    assert digest=='0644d313a153149893f7760d70473eaea03dceb4b30eac1444348b5b4c81d9dc'
    print('Record digest:',digest)
    for line in lines:
        graph=[[0]*8 for _ in SITES]
        edges=line.decode().split('\t')[-1]
        for edge in edges.split(',') if edges!='-' else ():
            v,_,indices=edge.rpartition('*')
            i,j=map(int,indices.split('-'))
            graph[i][j]=graph[j][i]=int(v or 1)
        yield graph


def echelon(rows):
    a=[list(v) for v in rows]
    piv=[]
    for k in range(len(a[0]) if a else 0):
        r=len(piv)
        p=next((i for i in range(r,len(a)) if a[i][k]%3),None)
        if p is None:continue
        a[p],a[r]=a[r],a[p]
        inv=a[r][k]%3
        a[r]=[x*inv%3 for x in a[r]]
        for i,row in enumerate(a):
            if i!=r and row[k]%3:
                n=row[k]
                a[i]=[(x-n*y)%3 for x,y in zip(row,a[r])]
        piv.append(k)
    return a[:len(piv)],piv


def low(graph):
    lines=set()
    deficient=0
    for S in SETS:
        mat=[[graph[i][j] for j in S] for i in SITES if i not in S]
        a,piv=echelon(mat)
        if len(piv)<3:return None
        if len(piv)==4:continue
        deficient+=1
        free=next(k for k in range(4) if k not in piv)
        x=[0]*8
        x[S[free]]=1
        for row,k in zip(a,piv):x[S[k]]=(-row[free])%3
        # Canonical projective line; (x,Gx) is specified by x.
        leading=next(v for v in x if v)
        lines.add(tuple(leading*v%3 for v in x))
    return deficient//2,sorted(lines)


def hyperplane_traces(lines):
    # The coordinates are the x components of the stabilizer labels (x,Gx).
    masks=set()
    for functional in product(range(3),repeat=8):
        if next((v for v in functional if v),0)!=1:
            continue
        indices=[i for i,v in enumerate(lines)
                 if sum(a*b for a,b in zip(functional,v))%3==0]
        if len(echelon([lines[i] for i in indices])[1])==7:
            masks.add(sum(1<<i for i in indices))
    return masks


def hafnian(graph,indices):
    if not indices:
        return 1
    first=indices[0]
    return sum(graph[first][j]*hafnian(graph,tuple(i for i in indices[1:] if i!=j))
               for j in indices[1:])%3


def main(archive):
    profiles=Counter()
    viable=[]
    for index,graph in enumerate(read_records(archive),1):
        result=low(graph)
        if result is None:
            continue
        deficient,lines=result
        rank=len(echelon(lines)[1])
        assert deficient%3==(35+hafnian(graph,tuple(SITES))**2)%3
        profiles[deficient,rank]+=1
        viable.append((index,deficient,lines))
    leaves={d for d,r in profiles if r<8}
    centers={d for d,r in profiles}
    pairs={(a,b) for a in leaves for b in leaves if a<=b and a+b in centers}
    assert pairs=={(9,9),(9,11)}
    assert all(r==7 for d,r in profiles if d in (9,11) and r<8)
    print('Low-span profiles:',sorted(profiles.items()))
    print('Admissible count pairs:',sorted(pairs))
    stats=[]
    for i,d,lines in viable:
        if d not in {a+b for a,b in pairs}:
            continue
        masks=hyperplane_traces(lines)
        universe=(1<<len(lines))-1
        pairs_count=sum((universe^m) in masks for m in masks)//2
        stats.append((i,d,len(lines),len(masks),pairs_count))
    assert stats==[(694,18,24,813,0),(695,18,24,1153,0),(696,18,24,1153,0),
                   (698,18,24,813,0),(703,18,24,910,0),(716,20,24,1180,0)]
    print('Center records, deficient pairs, low lines, rank-seven traces, complementary pairs:')
    for row in stats:
        print(*row)


if __name__=='__main__':
    main(sys.argv[1])
