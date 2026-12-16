"""Degree and interval choices on the two basins, and a small prime control."""
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit('Python assertions must be enabled')
here = Path(__file__).resolve().parent
counts = run_path(str(here/'basin-lengths.py'))
spectra, prime = counts['spectra'], counts['prime']


def arc(g, i, j):
    return (g[i] >> j) & 1


def edges(g):
    for i,j in combinations(range(len(g)), 2):
        assert (arc(g,i,j)+arc(g,j,i)) == 1
        yield (i,j) if arc(g,i,j) else (j,i)


def flip(g, e):
    a,b=e
    assert arc(g,a,b)
    h=list(g)
    h[a] ^= 1 << b
    h[b] ^= 1 << a
    return tuple(h)


def rot(i):
    return 3*(i//3)+(i+1)%3


def score(g):
    d=list(map(int.bit_count,g))
    gap={(i,j):d[j]-d[i] for i,j in edges(g)}
    best=max(gap.values())
    return best,sorted(e for e,v in gap.items() if 500*v >= 499*best)


def run(blocks, name, idx, totals):
    rows=tuple(map(int,(here/name).read_text().splitlines()[idx].split()[1:]))
    n=len(rows)
    assert sum(blocks)+3==n
    assert all(not arc(rows,i,i) and 0<=r<1<<n for i,r in enumerate(rows))
    assert prime(rows)
    assert all(arc(rows,rot(i),rot(j)) for i,j in edges(rows))
    best, selected=score(rows)
    print('order',n,'maximum gap',best,'selected',*selected)
    orbits=set()
    base=spectra(rows,blocks)
    assert sum(base)==totals[0]
    # Check marked totals and all tails by actually changing the relation.
    for v in sorted(totals):
        if not v:
            continue
        e=0,v
        other=spectra(flip(rows,e),blocks)
        assert sum(other)==totals[v]
        margins=[sum(base[k:])-sum(other[k:]) for k in range(3,n+1)]
        if v==1:
            assert margins[0]<0 and e not in selected
        elif e in selected:
            assert min(a-b for a,b in zip(base[3:],other[3:]))>0
            for _ in range(3):
                orbits.add(e)
                e=tuple(map(rot,e))
        print(0,v,'total',sum(other),'decrease',margins[0],
              'Hamiltonian decrease',margins[-1],'least tail decrease',min(margins))
    assert orbits==set(selected)


def simple(g):
    a=[0]*(len(g)+1)
    for size in range(3,len(g)+1):
        for v in combinations(range(len(g)),size):
            for s in permutations(v[1:]):
                word=(v[0],*s,v[0])
                if all(arc(g,i,j) for i,j in zip(word,word[1:])):
                    a[size]+=1
    return a


def seven():
    g=(50,60,57,81,96,72,7)
    assert prime(g)
    c=sum(simple(g))
    pivot=set(range(6))
    p=[sum(arc(g,w,v) for w in [6]) if v in pivot else 0.5 for v in range(7)]
    f0={(a,b) for a,b in edges(g) if p[a]>p[b]}
    assert len(f0)==8 and all(p[a]-p[b]==1 for a,b in f0)
    best,chosen=score(g)
    print('order 7 prime, base',c,'maximum gap',best,'selected',*chosen)
    # Enumerate paths by their initial vertex with no rotational convention.
    P=[[0]*7 for _ in g]
    for i in range(7):
        def visit(v,mask):
            P[i][v]+=1
            for j in range(7):
                if arc(g,v,j) and not (mask>>j)&1:
                    visit(j,mask|1<<j)
        visit(i,1<<i)
    for a,b in sorted(edges(g)):
        new=sum(simple(flip(g,(a,b))))
        assert new-c==P[a][b]-1-P[b][a]
        if (a,b) in f0:
            assert new>c
        if (a,b) in chosen:
            assert new<c
        print(a,b,new,new-c,'in F0',int((a,b) in f0))


if __name__=='__main__':
    run([3]*5,'score-basin-W.txt',1,
        {0:188912652,1:188917865,3:131096703,4:130964131})
    run([6,3,3,3,3,6],'score-basin-harden-check.txt',0,
        {0:190993844628354,1:190993904768269,3:154321991697011,
         4:155146724516343,6:146851027174297,7:146698461879967})
    seven()
