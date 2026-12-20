"""Independent reader of the positive Petersen witnesses. No producer imports."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def check(test, msg):
    if not test:
        raise ValueError(msg)


def rank_proof(n, edges, marks, mod):
    # In the kernel the edges at every selected vertex must be equal.
    # Identify them, then row-reduce the remaining degree equations.
    classes = [{e} for e in edges]
    chosen = [a+mod for a in range(n-1) if a%4 in (0,1)]
    for v in chosen:
        both = [C for C in classes if any(v in e for e in C)]
        classes = [C for C in classes if C not in both]+[set().union(*both)]
    locate = {e:i for i,C in enumerate(classes) for e in C}
    basis = {}
    def residual(row):
        while row and max(row) in basis:
            row = row ^ basis[max(row)]
        return row
    for v in range(n):
        R = set()
        for e in edges:
            if v in e:
                R ^= {locate[e]}
        R = residual(R)
        if R:
            basis[max(R)] = R
    check(len(classes)-len(basis)==2 and n-2*len(chosen)==1,"kernel dimension")
    # A difference is always zero exactly if its row reduces to zero.
    return [bool(residual({locate[marks[0]]}^{locate[e]})) for e in marks]


def ring(C):
    return list(zip(C[-1:]+C[:-1],C))


def components_ok(A,removed):
    live = (1<<len(A))-1-removed
    front = live & -live
    live ^= front
    while front:
        new = 0
        while front:
            b = front & -front
            new |= A[b.bit_length()-1]
            front ^= b
        front = new & live
        live ^= front
    return not live


def verify(case, mode):
    check(case["mode"]==mode and len(case["nodes"])==10,"case")
    # The edge order defines contact IDs. Generate directly from distances.
    graph = [(a,b) for a,b in combinations(range(10),2)
             if (b<5 and b-a in (1,4)) or (a>=5 and b-a in (2,3))
             or (a<5<=b and b==a+5)]
    check(len(graph)==15,"Petersen")
    eids = {frozenset(e):j for j,e in enumerate(graph)}
    private, cost, owners = 15, {}, {}
    required, protect = set(), set()
    for v,node in enumerate(case["nodes"]):
        m = 3 if mode in ("unit","single") else 3+v%3
        n = 4*m+1
        check(node["m"]==m, "piece size")
        ends = {1:(v+5)%10, 3:(v//5)*5+(v+(1 if v<5 else 2))%5,
                8:(v//5)*5+(v-(1 if v<5 else 2))%5}
        E = []
        Q = []
        marks = []
        for d in (1,3):
            for a in range(n):
                b = (a+d)%n
                Q.append((a,b))
                if d==3 and a in ends:
                    marks.append((a,b))
                    j = eids[frozenset((v,ends[a]))]
                    E.extend([(a+private,j),(b+private,j)])
                else:
                    E.append((a+private,b+private))
        check(rank_proof(n,Q,marks,0)==[False,True,False],"first marked test")
        check(rank_proof(n,Q,marks,1)==[False,False,True],"second marked test")
        private += n
        signs = int(node["signs"],16)
        chosen = {i for i in range(len(E)) if signs>>i&1}
        if mode=="unit" or (mode=="mixed" and v in {0,1,5,7}):
            wanted = set(range(len(E)))
            required.add(v)
            if mode=="unit":
                protect.add(eids[frozenset((v,ends[1]))])
        elif mode=="bypass" or (mode=="single" and v==0) or (
                mode=="mixed" and v in (3,8)):
            wanted = {n+4,n+10}
            if mode=="bypass":
                wanted.add(v)
            required.add(v)
        else:
            wanted = set()
        check(chosen==wanted and 0<=signs<1<<len(E),"weights")
        for k,(a,b) in enumerate(E):
            e = frozenset((a,b))
            check(len(e)==2 and e not in cost,"loop or multiple edge")
            cost[e] = int(k in chosen)
            owners[e] = v

    n = private
    A = [0]*n
    for a,b in cost:
        A[a] |= 1<<b
        A[b] |= 1<<a
    check(all(row.bit_count()==4 for row in A),"regularity")
    check(not any(A[a]&A[b] for a,b in cost),"triangle")
    count = 0
    for r in range(3):
        for R in combinations(range(n),r):
            check(components_ok(A,sum(1<<j for j in R)),"vertex separation")
            count += 1
    check(sum(cost.values())%2==0,"total parity")
    frequency = Counter()
    for C in case["cover"]:
        check(len(C)>=3 and set(C)<=set(range(10)) and len(set(C))==len(C),"cover cycle")
        frequency.update(eids[frozenset((a,b))] for a,b in ring(C))
    check(all(k==2 for k in frequency.values()) and protect<=frequency.keys(),"active links")
    high = set(range(10))
    seen = Counter(v for i in frequency for v in graph[i])
    check(required<=seen.keys(),"required vertices")
    high -= {v for v in required if seen[v]==2}
    forest = [set([v]) for v in range(10)]
    for i in frequency:
        a,b = graph[i]
        if a in high and b in high:
            check(forest[a]!=forest[b],"cycle missing adjustable turns")
            both = forest[a]|forest[b]
            for v in both:
                forest[v] = both

    used = set()
    check(len(case["cycles"])>=len(case["cover"]),"lift count")
    for number,C in enumerate(case["cycles"]):
        check(len(C)>=3 and all(type(v)==int and 0<=v<n for v in C)
              and len(set(C))==len(C), "simple cycle")
        weight = 0
        labels = []
        for a,b in ring(C):
            e = frozenset((a,b))
            check(e in cost and e not in used,"edge membership or reuse")
            used.add(e)
            weight ^= cost[e]
            if not labels or labels[-1]!=owners[e]:
                labels.append(owners[e])
        check(weight==0,"cycle weight")
        if len(labels)>1 and labels[0]==labels[-1]:
            labels.pop()
        if number<len(case["cover"]):
            D = case["cover"][number]
            check(len(labels)==len(D) and any(labels==D[j:]+D[:j] for j in range(len(D))),
                  "ordered projection to cover")
        else:
            check(len(labels)==1,"expected internal cycle")
    check(used==set(cost),"partition coverage")
    return n,len(cost),len(case["cover"]),len(case["cycles"]),count


if __name__=="__main__":
    where = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("witness")
    for name in ("unit","mixed","single","bypass"):
        src = json.loads((where/(name+".json")).read_bytes())
        print(name,*verify(src,name),flush=True)
