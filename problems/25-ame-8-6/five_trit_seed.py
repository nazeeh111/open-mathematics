"""Exact F3 certificate for an eight-trit rank-nine code with a rank-27 five-site reduction."""
from collections import Counter
from itertools import combinations, product

# Coordinates are (x_0,...,x_7,z_0,...,z_7), with Z and X phased modulo 3.
GENERATORS = tuple(tuple(map(int,s)) for s in (
    '1111100000000000', '0000000011112000', '2110112100102102',
    '2212122022200011', '0111010110200022', '1100212111100220',
))


# Equivalent graph form, to reuse trit_opt.py without a separate optimizer.
GRAPH = tuple(tuple(map(int,s)) for s in (
    '01112000','10020002','10001210','12002120',
    '20120001','00210010','00120101','02001010',
))
CHECKS = ((0,0,1,1,1,1,0,0),(0,1,1,0,1,0,1,1))


def verify_graph_form():
    # Fourier transform at site zero and remove a diagonal quadratic phase.
    diagonal=(0,1,2,2,0,0,0,0)
    assert all(GRAPH[i][j]==GRAPH[j][i] for i,j in combinations(range(8),2))
    for v in GENERATORS:
        x=list(v[:8])
        z=list(v[8:])
        x[0],z[0]=z[0],(-x[0])%3
        phase=[(a-b*c)%3 for a,b,c in zip(z,x,diagonal)]
        assert all(sum(a*b for a,b in zip(x,c))%3==0 for c in CHECKS)
        assert phase==[sum(a*b for a,b in zip(x,row))%3 for row in GRAPH]
    assert len(rref([list(c)+[0]*8 for c in CHECKS])[0])==2


def rref(rows):
    work = [list(row) for row in rows]
    pivots = []
    for j in range(16):
        i = len(pivots)
        k = next((k for k in range(i,len(work)) if work[k][j]), None)
        if k is None:
            continue
        work[i],work[k] = work[k],work[i]
        work[i] = [x*work[i][j]%3 for x in work[i]]
        for k in range(len(work)):
            if k != i:
                work[k] = [(x-work[k][j]*y)%3 for x,y in zip(work[k],work[i])]
        pivots.append(j)
    return work[:len(pivots)],pivots


def perpendicular(rows):
    constraints = [tuple((-x)%3 for x in v[8:])+tuple(v[:8]) for v in rows]
    reduced,pivots = rref(constraints)
    basis=[]
    for col in range(16):
        if col in pivots:
            continue
        v=[0]*16
        v[col]=1
        for row,j in zip(reduced,pivots):
            v[j]=-row[col]%3
        basis.append(v)
    return basis


def span(rows):
    values=[(0,)*16]
    for row in rows:
        values=[tuple((x+k*y)%3 for x,y in zip(word,row))
                for word in values for k in range(3)]
    return values


def support(v):
    return sum((1<<i) for i in range(8) if v[i] or v[i+8])


def commute(x,y):
    return sum(a*d-b*c for a,b,c,d in zip(x[:8],x[8:],y[:8],y[8:]))%3==0


def main():
    verify_graph_form()
    rows,pivots=rref(GENERATORS)
    assert len(rows)==6 and all(commute(a,b) for a,b in combinations(rows,2))
    stabilizer=span(rows)
    masks=list(map(support,stabilizer))
    weights=Counter(m.bit_count() for m in masks)
    assert weights=={0:1,5:30,6:134,7:282,8:282}
    ranks={s:243//sum((m & ~s)==0 for m in masks) for s in range(256) if s.bit_count()==5}
    assert ranks[31]==27 and Counter(ranks.values())=={27:2,81:7,243:47}
    print('Five-site trit ranks:',dict(Counter(ranks.values())),
          'rank-27 masks',[s for s in ranks if ranks[s]==27])

    normal = perpendicular(rows)
    for row,j in zip(rows,pivots):
        normal=[tuple((x-v[j]*y)%3 for x,y in zip(v,row)) for v in normal]
    logical,_=rref(normal)
    assert len(logical)==4
    reps=span(logical)
    supports=[{support(tuple((a+b)%3 for a,b in zip(s,v))) for s in stabilizer} for v in reps]
    minimum=Counter(min(m.bit_count() for m in ms) for ms in supports)
    assert minimum=={0:1,3:28,4:52}
    cuts={s:frozenset(i for i,ms in enumerate(supports) if any(m & ~s==0 for m in ms))
          for s in range(256) if s.bit_count()==4}
    assert all(len(group)==9 for group in cuts.values())
    abelian=Counter(group for group in cuts.values() if all(
        commute(reps[i],reps[j]) for i,j in combinations(group,2)))
    assert Counter(abelian.values())=={2:3}
    print('Abelian cuts and repetition counts:',sum(abelian.values()),dict(Counter(abelian.values())))
    print('Minimum logical weights:',dict(minimum))
    for size in (1,2):
        missing={m:set(range(81)).difference(*(g for s,g in cuts.items() if not m&~s))
                 for m in range(256) if m.bit_count()==size}
        hist=Counter(len(g) for g in missing.values())
        print('Missing logical labels for support size',size,dict(sorted(hist.items())))
        if size==1:
            assert all(len(g)==(2 if m==128 else 0) for m,g in missing.items())
            print('Last site missing physical representatives:',
                  sorted(reps[j] for j in missing[128]))
        else:
            assert all(missing.values())


if __name__=='__main__':
    main()
