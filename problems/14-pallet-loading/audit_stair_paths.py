"""Compare DAG reachability with explicit paths and direct skeleton propagation."""
from collections import Counter
from itertools import product
from random import Random
from audit_uniform_stairs import need,region,exact,staircase,cells
from stair_reader import Boundary,H,V,append,boundary,labeling,domain
rng=Random(20053)
checks=Counter()


def direct(B,up,left,dn,end):
    """All individual blocks, all horizontal shifts, no word preprocessing."""
    a,b=B.a,B.b
    top=up[1]
    z=dn[1]
    if top<=z or (top-z)%b:return []
    n=(top-z)//b
    answer=[]
    def trace(todo,x,run):
        y=top-b*(1+len(todo))
        if not cells((x,y,a*b,b))<=B.F:return
        todo=todo+((x,y),)
        if len(todo)<n:
            for d in range(1-a,a):
                if d==0 and run+1>=a:continue
                trace(todo,x+b*d,1 if d else run+1)
            return
        if x!=end:return
        checks['geometric paths']+=1
        graph={}
        for x,y in todo:
            for j in range(b):
                single=cells((x+a*j,y,a,b))
                for p,adj in boundary(single).items():graph.setdefault(p,set()).update(adj)
        for d,labels in [(a,B.fa),(b,B.fb)]:
            calc=labeling(graph,d,up)
            need(calc is not None)
            for v,w in calc.items():
                if v not in labels:continue
                g=labels[up]
                for axis,u in w:g=append(g,axis,u,d)
                if g!=labels[v]:return
        answer.append(todo)
    trace((),left,1)
    return answer


def compare(F,a,b,origin):
    B=Boundary(F,a,b,origin)
    if not B.valid or not B.up:return
    checks['regions']+=1
    top=max(y for x,y in B.up)
    low=min((y for x,y in B.down),default=top)
    if top-low>6*b:return
    up=sorted((x,y) for x,y in B.up if y==top)
    dn=sorted((x,y) for x,y in B.down if y==low)
    if not dn:return
    options=[(up[0],dn[-1]),(up[-1],dn[0])]
    if len(up)>1 or len(dn)>1:options.append((rng.choice(up),rng.choice(dn)))
    for u,v in set(options):
        for i,j in product(range(a),repeat=2):
            path=B.stair(u,i,v,j)
            full=direct(B,u,u[0]-i*b,v,v[0]-j*b)
            need(bool(path)==bool(full),('reachability mismatch',F,u,i,v,j,path,full))
            checks['endpoint pairs']+=1
            if path:
                expanded=tuple((x,y+q*b) for x,y,k in path for q in range(k-1,-1,-1))
                need(expanded in full)
                checks['accepted']+=1
                checks['sections']+=len(path)
                checks['maximum depth']=max(checks['maximum depth'],len(expanded))


def main():
    for a,b in [(2,3),(3,4),(3,5),(4,5)]:
        for moves in [[(0,1)],[(0,1),(1,1)],[(0,1),(1,1),(-1,1)],
                      [(0,1),(a-1,1),(1-a,1),(a-1,1)],
                      [(0,a-1),(1,1),(-1,1)]]:
            F=staircase(a,b,moves)
            compare(F,a,b,(b-1,0))
            compare({(y,x) for x,y in F},a,b,(0,0))
        for k in [2,3,4]:
            F=region([(0,0,(a+3)*b,k*b)])
            compare(F,a,b,(b-1,0))
        print('direct comparison',a,b,dict(checks),flush=True)
    print('PASS')

if __name__=='__main__':main()
