"""Independent small-instance and marked-row checks for the spatial algorithm."""
from itertools import combinations, permutations, product
from math import factorial

from marked_diagrams import decode_side,diagram_orders,trace
from page_shell import model
from closure import problem
from short_seam_runs import labels_of
from spatial_conflicts import prepare,solve
from strip_join import orders
from longitudinal_code import valid_order


def reduced_diagram(order,marks):
    selected = set(marks)
    path = list(range(min(marks),max(marks)+1))
    boundary = [v for v in order if min(marks)<=v<=max(marks)]
    start = next(i for i,v in enumerate(boundary) if v in selected)
    boundary = boundary[start:]+boundary[:start]
    while True:
        for i,(u,v) in enumerate(zip(path,path[1:])):
            if u not in selected and v not in selected and abs(boundary.index(u)-boundary.index(v))==1:
                del path[i:i+2]
                boundary.remove(u)
                boundary.remove(v)
                break
        else:
            break
    group = {}
    j = -2
    for v in boundary:
        if v in selected:
            j += 2
        group[v] = j if v in selected else j+1
    arcs = [[],[]]
    for i,(u,v) in enumerate(zip(path,path[1:])):
        assert group[u]!=group[v]
        arcs[(min(marks)+i)%2].append(tuple(sorted((group[u],group[v]))))
    top,bottom = (decode_side(len(marks),side) for side in arcs)
    seen = trace(len(marks),top,bottom)
    observed = tuple(group[v]//2 for v in marks)
    assert seen is not None and observed in (seen,seen[::-1])


def extremal_examples():
    from universal_order import assignment,construct_lanes,verify_stack
    for s,groups in ((2,3),(3,2)):
        k = s*groups
        n,w = assignment(k,half=2*s)
        seen = set()
        for blocks in product(permutations(range(1,s+1)),repeat=groups):
            stack,marks = construct_lanes([2*v for block in blocks for v in block],2*s)
            rank = verify_stack(n,w,stack)
            seen.add(tuple(sorted(marks,key=rank.__getitem__)))
        assert len(seen)==factorial(s)**groups
    for n in (8,16,32):
        cols = list(range(0,n,2))+list(reversed(range(1,n,2)))
        stack = tuple(r*n+c for c in cols for r in (range(3) if c%2==0 else (2,1,0)))
        w = labels_of(n,stack)
        rows,pages = model(n,w)
        assert valid_order(stack,[(a,b,p) for p,page in enumerate(pages) for a,b in page])
        k = n//8
        assert 2*prepare(n,w)[-1]>=k*(6*k-1)


def check():
    extremal_examples()
    count = 0
    for n in range(3,9):
        for order in orders(1,n):
            for marks in combinations(range(n),min(4,n)):
                reduced_diagram(order,marks)
                count += 1
    patterns = set(diagram_orders((0,2,3),4))
    for order in orders(1,4):
        assert tuple(v for v in order if v!=1) in patterns
    print(f"Checked {count} marked orders and the literal decoder.",flush=True)
    for n in range(1,4):
        good = {labels_of(n,w) for w in orders(3,n)}
        for raw in product('01',repeat=5*n-3):
            word = ''.join(raw)
            order = solve(n,word)
            assert (order is not None)==(word in good)
            if order is not None:
                rows,pages = model(n,word)
                assert valid_order(order,[(a,b,p) for p,page in enumerate(pages) for a,b in page])
                mass = prepare(n,word)[-1]
                degree = [sum(i!=j and not ((rows[i]>>j|rows[j]>>i)&1) for j in range(3*n))
                          for i in range(3*n)]
                for i,j in combinations(range(3*n),2):
                    if not ((rows[i]>>j|rows[j]>>i)&1):
                        assert abs(i%n-j%n)+abs(i//n-j//n)<=degree[i]+degree[j]
                assert mass<=4*sum(degree)
        print(f"Width {n}: all {2**(5*n-3)} raw inputs.",flush=True)
    # Odd parity determines the lower east edges from the upper ones and the seams.
    from strip_join import hinges
    n = 4
    good = {labels_of(n,w) for w in orders(3,n)}
    for raw in product(range(2),repeat=3*n-1):
        east = [raw[:n-1]]
        seams = (raw[n-1:2*n-1],raw[2*n-1:])
        for seam in seams:
            east.append([1^x^a^b for x,a,b in zip(east[-1],seam,seam[1:])])
        word = ''.join(str(east[a//n][a%n] if page<2 else seams[a//n][a%n])
                       for a,_,page in hinges(3,n))
        answer = solve(n,word)
        assert (answer is not None)==(word in good)
        if answer is not None:
            assert labels_of(n,answer)==word and valid_order(answer,problem(n,word)[0])
    print("Width 4: all 2048 locally valid inputs.",flush=True)
    for word in ('0000011011100011001000','101110110001010111010001100'):
        assert solve((len(word)+3)//5,word) is None


if __name__=='__main__':
    check()
