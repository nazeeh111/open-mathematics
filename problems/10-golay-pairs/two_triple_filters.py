"""Check six-term filters supported on two translates of a three-point progression."""
from functools import lru_cache
from itertools import product
import json
from six_tap_boundaries import raw_candidates
from quaternary_lifts import scan

LETTERS=((0,0),(-1,-1),(-1,1),(1,-1),(1,1))


def coefficients(p,root):
    # D/a lies in (0,1), (1,2) or (2,infinity). One representative of
    # each interval suffices to recover the ordering of the same six taps.
    allowed=set(scan(p,6)['surviving_coefficients'])
    out=set()
    for word in raw_candidates('PPP',allowed,p,root):
        for D in (2,4,8):
            exps=(0,3,6,D,D+3,D+6)
            by_position=dict(zip(sorted(exps),word))
            out.add(tuple(by_position[e] for e in exps))
    return sorted(out)


@lru_cache(None)
def windows(width):
    n=width+2
    records=[]
    for digits in product(range(5),repeat=n):
        nz=[j for j,x in enumerate(digits) if x]
        if nz and nz[-1]-nz[0]+1!=len(nz):
            continue
        code=sum(x*5**j for j,x in enumerate(digits))
        triples=tuple((code//5**j)%125 for j in range(width))
        records.append((code%5**(n-1),code//5,triples))
    return records


def closure(transitions, start=0):
    todo=[start]
    reached={start}
    while todo:
        v=todo.pop()
        for w in transitions.get(v,()):
            if w not in reached:
                reached.add(w)
                todo.append(w)
    return reached


def survives(w,p,root,width):
    left,right=w[:3],w[3:]
    e=[]; f=[]
    for code in range(125):
        cols=[LETTERS[(code//5**j)%5] for j in range(3)]
        e.append(sum(a*right[2-j]-root*b*left[j] for j,(a,b) in enumerate(cols))%p)
        f.append(sum(root*b*right[j]-a*left[2-j] for j,(a,b) in enumerate(cols))%p)
    # Low-order digits index decreasing physical positions; both label
    # strings are read in that same direction.
    edges=[(a,b,tuple(e[j] for j in q),tuple(f[j] for j in q))
           for a,b,q in windows(width)]
    while True:
        forward={};backward={}
        for a,b,_,_ in edges:
            forward.setdefault(a,[]).append(b)
            backward.setdefault(b,[]).append(a)
        states=closure(forward)&closure(backward)
        labels={t for _,_,t,_ in edges}&{t for _,_,_,t in edges}
        kept=[v for v in edges if v[0] in states and v[1] in states and v[2] in labels and v[3] in labels]
        if len(kept)==len(edges):return any(a or b for a,b,_,_ in kept)
        edges=kept


def terminating_example():
    a=(-1,1,1,-1,-1,-1,-1,-1,-1,1)
    b=(-1,1,1,1,-1,1,-1,1,1,-1)
    w=(1,1,3,1,2,2)
    assert all(sum(a[i]*a[i+k]+b[i]*b[i+k] for i in range(10-k))==0 for k in range(1,10))
    assert all(sum(a[k-j]*w[5-j]-2*b[k-j]*w[j] for j in range(6) if 0<=k-j<10)%5==0
               for k in range(15))
    assert survives(w,5,2,3)


if __name__=='__main__':
    if not __debug__:raise ValueError('run with assertions enabled')
    terminating_example()
    report={}
    for p,root in ((13,5),(17,4)):
        rows=coefficients(p,root)
        totals=[len(rows)]
        for width in (1,2,3):
            rows=[w for w in rows if survives(w,p,root,width)]
            totals.append(len(rows))
        for w in rows:
            left,right=w[:3],w[3:]
            assert right==left or right==tuple(-x%p for x in left)
        report[p]={'stage_totals':totals,'reciprocal_binomial_inflations':rows}
    print(json.dumps(report,indent=2,sort_keys=True))
