"""Find layer witnesses in the two examples. Python standard library only."""
from itertools import combinations,product
from pathlib import Path
from collections import defaultdict
import json

def example(theta):
    k = 4 if theta else 5
    u = 6*k + 2*theta
    X = list(range(u))
    sides = ([list(range(u))+[0]] if not theta else
             [[24]+list(range(8*i,8*i+8))+[25] for i in range(3)])
    B = [(v,w) for path in sides for v,w in zip(path,path[1:])]
    p = [0]*u
    for path in sides:
        for j,x in enumerate(path):
            p[x] = j%2
    T = {u+6*i:[] for i in range(5)}
    R = [u+6*i for i in range(5)]
    for i in range(k):
        for j in range(5):
            T[u+6*i+j].append(u+6*i+j+1)
            T[u+6*i+j+1]=[]
        for a,(s,t) in enumerate([(0,4),(1,3),(1,5),(2,4),(2,5),(3,5)]):
            T[R[i]+s].append(k*a+i)
            T[R[i]+t].append(k*a+i)
    if theta:
        T[R[-1]]=[24,25]
    A = [(v,w) for v in sorted(T) for w in T[v]]
    C = list(zip(R,R[1:]+R[:1]))
    E = B+A+C
    assert all(len(T[v]) == 3-(v in R) for v in T)
    return X,B,p,T,R,E

def connected(X,B,W):
    if not W:return False
    seen={next(iter(W))}
    while True:
        more={z for x,y in B if {x,y}<=W and {x,y}&seen for z in [x,y]}-seen
        if not more:return seen==W
        seen.update(more)

def admissible(row):
    return all(len(x)%2 == 0 and len(set(x))<=1 for x in
               ([b for i,b in row if i==j] for j in [0,1]))

def find(theta):
    X,B,p,T,R,E = example(theta)
    def cases():
        if theta:
            # A prefix of each suspended path at the common end.
            for a,b,c in product(range(9),repeat=3):
                yield {24}|set(range(a))|set(range(8,8+b))|set(range(16,16+c))
        else:
            for l in range(1,30):
                for i in range(30):
                    yield {(i+a)%30 for a in range(l)}
    def options(v,t):
        if t in X:
            return [((j,1^p[t]^(j*(t in W))),{(v,t):j}) for j in [0,1]]
        d={}
        for row in product(*(options(t,z) for z in T[t])):
            bits=[a for a,_ in row]
            for j,b in product(range(2),repeat=2):
                if admissible(bits+[(j,b^1)]):
                    d[j,b]={(v,t):j}
                    for _,q in row:d[j,b].update(q)
        return list(d.items())
    def plug():
        # Check the cycle directly by the four possible edge states.
        table=[]
        for v in R:
            choices={}
            for (a,q),(b,r) in product(*(options(v,t)for t in T[v])):
                for i,j in product(range(4),repeat=2):
                    if admissible([a,b,(i//2,(i%2)^1),(j//2,j%2)]):
                        choices[i,j]=q|r
            table.append(choices)
        for states in product(range(4),repeat=5):
            if all((states[i-1],states[i]) in table[i] for i in range(5)):
                out={}
                for i,v in enumerate(R):
                    out[v,R[(i+1)%5]]=states[i]//2
                    out.update(table[i][states[i-1],states[i]])
                return out
    for W in cases():
        assert connected(X,B,W) and connected(X,B,set(X)-W)
        out=plug()
        if out is None:continue
        for e in B:out[e]=0
        for side in [W,set(X)-W]:
            q=[min(side)]
            step={}
            for v in q:
                for e in B:
                    if v not in e:continue
                    w=e[0]+e[1]-v
                    if w in side and w not in q:
                        q.append(w)
                        step[w]=e
            for v in q[:0:-1]:
                out[step[v]] = sum(out[e] for e in E if v in e)%2
            assert sum(out[e]for e in E if q[0]in e)%2==0
        assert set(E)==set(out)
        return dict(n=len(X)+len(T),shore=sorted(W),layers="".join(str(out[e]) for e in E))
    raise ValueError("no witness")

if __name__=='__main__':
    print(json.dumps([find(flag) for flag in (False,True)],indent=2))
