"""Independent checks on the middle-run monitor, witnesses and the repeated frame."""
from itertools import combinations
from bisect import bisect_left
from random import Random

from band_orders import coord
from clause_bank import FRAMES, build_bank, exposed_witnesses
from closure import close, problem
from damaged_spine import run_certificate
from middle_runs import bounded_search, centers, exists, possibly_split, solve, transitions, within_budget
from short_seam_runs import both_extremes, labels_of
from strip_join import orders
from longitudinal_code import valid_order

TOPO = (0,6,7,8,9,12,17,16,3,4,5,26,13,14,1,2,27,29,28,15,30,34,35,22,21,20,33,32,31,18,19,23,38,25,24,11,10,37,36)
POSETCOVER = ((0,),(1,),(2,3,4),(5,7,8),(6,9),(10,),(11,12))
FOLDCOVER = ((0,),(1,),(2,3,4,7,8,9),(5,10),(6,11,12))


def reach(n,labels):
    arcs,pairs = problem(n,labels)
    rows = [0]*(3*n)
    for a,b,_ in arcs:
        rows[a] |= 1<<b
    for k in range(3*n):
        for j in range(3*n):
            if rows[j]>>k&1:
                rows[j] |= rows[k]
    return rows,arcs,pairs


def check_split(n,labels):
    rows,arcs,_ = reach(n,labels)
    expected = sum(any(z not in (a,b) and not rows[z]>>a&1 and not rows[b]>>z&1
                       for z in range(n,2*n))
                   for a,b,_ in arcs if n<=a<2*n and n<=b<2*n)
    assert possibly_split(n,labels)==expected


def monitor(tags,r,radius,increasing_only):
    states = {((None,)*r,-1,0):0}
    for tag in tags:
        following = {}
        for state,cost in states.items():
            for new,d in transitions(state,tag,radius,increasing_only):
                following[new] = min(following.get(new,len(tags)+1),cost+d)
        states = following
    return min(states.values())


def certificate(n,order,kept):
    word = labels_of(n,order)
    middle = [v-n for v in order if n<=v<2*n and v-n in kept]
    seq = sorted(kept)
    index = {c:i for i,c in enumerate(seq)}
    runs = []
    for c in middle:
        if not runs or abs(index[c]-index[runs[-1][-1]])!=1:
            runs.append([])
        runs[-1].append(c)
    by_col = {c:i for i,run in enumerate(runs) for c in run}
    omitted = set(range(n))-kept
    marks = omitted | {0,n-1}
    for a,b in zip(seq,seq[1:]):
        if by_col[a]!=by_col[b]:
            marks.update((a,b))
    rank = {v:i for i,v in enumerate(order)}
    for base in (0,2*n):
        sign = [rank[base+c]<rank[n+c] for c in range(n)]
        marks.update(c for c in range(1,n-1) if sign[c-1]==sign[c]==sign[c+1])
    slabs = []
    for run in runs:
        slabs.append([run[0]])
        for a,b in zip(run,run[1:]):
            if abs(a-b)!=1:
                slabs.append([])
            slabs[-1].append(b)
    near = {j for c in marks for j in range(max(0,c-3),min(n,c+4))}
    removed = {row*n+c for row in (0,2) for c in near} | {n+c for c in omitted}
    tags = run_certificate(n,order,slabs,removed,word,2*(9*(2*len(slabs)+1)+2*len(removed)))
    return tags


def lis(values):
    tail = []
    for v in values:
        j = bisect_left(tail,v)
        if j==len(tail):
            tail.append(v)
        else:
            tail[j]=v
    return len(tail)


def bank_test():
    n = 13
    frame = FRAMES[2]
    rows,arcs,pairs = reach(n,frame.labels)
    assert all(TOPO.index(a)<TOPO.index(b) for a,b,_ in arcs)
    mid = lambda order: [x-n for x in order if n<=x<2*n]
    assert lis(mid(TOPO))==7
    good = exposed_witnesses(2)['000']
    assert valid_order(good,arcs) and lis(mid(good))==5
    forced = close(n,arcs,pairs)
    for blocks,relation in ((POSETCOVER,rows),(FOLDCOVER,forced)):
        assert sorted(c for block in blocks for c in block)==list(range(n))
        assert all(i<j and relation[n+j]>>(n+i)&1 for block in blocks for i,j in zip(block,block[1:]))
    for copies in (2,3,4):
        bank = build_bank([2]*copies,['000']*copies)
        width = bank.width
        assert valid_order(bank.order,problem(width,bank.labels)[0])
        assert lis([x for x in bank.order if width<=x<2*width])==5*copies
        topological = []
        for j in range(copies):
            for cell in (reversed(TOPO) if j%2 else TOPO):
                row,col = divmod(cell,13)
                topological.append(row*width+13*j+(12-col if j%2 else col))
        position = {v:i for i,v in enumerate(topological)}
        assert all(position[a]<position[b] for a,b,_ in problem(width,bank.labels)[0])
        assert lis([v for v in topological if width<=v<2*width])==7*copies


def main():
    rng = Random(21)
    for n in (5,8,10):
        for _ in range(3):
            tags = [(rng.randrange(4),rng.randrange(4),i) for i in range(n)]
            middle = sorted(range(n),key=lambda i:coord(tags[i],i))
            for r in (1,2,3):
                for up in (False,True):
                    cost = monitor(tags,r,3,up)
                    assert within_budget(middle,r,cost,up)
                    assert cost==0 or not within_budget(middle,r,cost-1,up)
    for n in range(1,5):
        profiles = {}
        for order in orders(3,n):
            w = labels_of(n,order)
            if w not in profiles:
                check_split(n,w)
            middle = tuple(v-n for v in order if n<=v<2*n)
            profiles.setdefault(w,set()).add(middle)
        if n<=3:
            from itertools import product
            for digits in product('01',repeat=5*n-3):
                w = ''.join(digits)
                assert solve(n,w)==(w in profiles)
            for w,perms in profiles.items():
                for r,k in ((1,0),(1,1),(2,0)):
                    assert exists(n,w,min(n,r),min(n,k))==any(within_budget(m,r,min(n,k)) for m in perms)
        print(f"Width {n}: checked {len(profiles)} feasible inputs.")
    # Reverse an odd number of whole packets in a long increasing packet fold.
    n = 51
    columns = list(range(13))+list(reversed(range(13,38)))+list(range(38,n))
    order = tuple(row*n+c for c in columns for row in (range(3) if c%2==0 else (2,1,0)))
    assert valid_order(order,problem(n,labels_of(n,order))[0])
    certificate(n,order,set(range(n))-{8,18,39})
    for order in (both_extremes(6),both_extremes(6)[::-1]):
        n = len(order)//3
        certificate(n,order,set(range(n))-{10,20})
    bits = labels_of(2,(1,3,5,4,2,0))
    assert bounded_search(2,bits,2,0,1,0)
    assert not bounded_search(2,bits,2,0,1,0,True)
    assert bounded_search(2,bits,2,0,1,1,True)
    bits = '100111110001011011010010000'
    assert centers(6,bits)==0 and exists(6,bits,1,4,True) and not exists(6,bits,1,3,True)
    rows,_,_ = reach(6,bits)
    assert max(len(s) for k in range(7) for s in combinations(range(6),k)
               if all(not(rows[6+j]>>(6+i)&1) for i,j in combinations(s,2)))==3
    bank_test()
    print("Verified the run monitor, forward and reversed slabs, omissions, and repeated frame.")


if __name__=='__main__':
    main()
