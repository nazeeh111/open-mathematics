"""Read the explicit order 33 certificate without the producing code."""
import json
from copy import deepcopy
from itertools import combinations
from collections import Counter, deque
from pathlib import Path
import sys

def need(b, reason):
    if not b:
        raise ValueError(reason)

def edges(w):
    return [tuple(sorted((a,b))) for a,b in zip(w,w[1:]+w[:1])]

def reachable(A,S):
    todo=[min(S)]
    seen=set(todo)
    while todo:
        u=todo.pop()
        for v in A[u]:
            if v in S and v not in seen:
                seen.add(v)
                todo.append(v)
    return seen==S

def eight(A,S,T):
    # Use each undirected edge as a pair of unit arcs. The residual
    # capacity of u -> v is positive unless that arc is currently used.
    used=set()
    for _ in range(8):
        pred={v:None for v in S}
        todo=deque(S)
        while todo:
            u=todo.popleft()
            if u in T:
                break
            for v in A[u]:
                if v not in pred and (u,v) not in used:
                    pred[v]=u
                    todo.append(v)
        else:
            raise ValueError(("cut",S,T,sorted(pred)))
        while pred[u] is not None:
            v=pred[u]
            if (u,v) in used:
                used.remove((u,v))
            else:
                used.add((v,u))
            u=v
    # Recheck the flow without referring to the searches.
    div=[0]*len(A)
    for u,v in used:
        need(v in A[u] and (v,u) not in used,"capacity")
        div[u]+=1
        div[v]-=1
    need(sum(div[u] for u in S)==8 and sum(div[u] for u in T)==-8,"value")
    need(all(not d or i in (S | T) for i,d in enumerate(div)),"conservation")

def read(obj, cuts=True):
    n=obj["vertices"]
    need(type(n) is int and n==33,"order")
    V=set(range(n))
    A=[set() for _ in V]
    E=set()
    for u,v in obj["edges"]:
        need(type(u) is int and type(v) is int and 0<=u<v<n and (u,v) not in E,"simple")
        E.add((u,v))
        A[u].add(v)
        A[v].add(u)
    need(all(len(B)==4 for B in A),"degrees")
    need(all(not A[u]&A[v] for u,v in E),"triangle")
    C=obj["square"]
    need(C==[0,1,2,3] and set(edges(C))<=E,"square")
    J=V-set(C)
    need(reachable(A,J) and all(reachable(A,J-{v}) for v in J),"residual graph")
    mu=sum(len(A[v]&J) for v in J)//2-len(J)+1
    need(mu==26,"cycle rank")
    seen=set()
    for part in obj["sets"]:
        Z=set(part)
        need(Z<=J and len(Z)==len(part)==8 and not Z&seen,"disjoint sets")
        c=sum(len(A[v]&Z) for v in C)
        t=sum((1+len(A[v]&Z))//2 for v in J-Z)
        need((c,t)==(4,2),"weight")
        seen.update(Z)
    need(len(seen)==16,"two sets")
    cover=Counter()
    lengths=[]
    need(len(obj["layers"])==2,"number of layers")
    for layer in obj["layers"]:
        N=[set() for _ in V]
        for w in layer:
            need(len(w)>=4 and not len(w)%2 and len(w)==len(set(w)) and
                 all(type(v) is int and v in V for v in w),"simple even cycle")
            for e in edges(w):
                need(e in E,"edge")
                u,v=e
                N[u].add(v)
                N[v].add(u)
                cover[e]+=1
            lengths.append(len(w))
        need(all(len(X)%2==0 for X in N),"even degrees")
        colour={}
        for i in range(n):
            if i in colour:
                continue
            colour[i]=0
            q=deque([i])
            while q:
                u=q.popleft()
                for v in N[u]:
                    if v not in colour:
                        colour[v]=1-colour[u]
                        q.append(v)
                    need(colour[v]!=colour[u],"bipartite")
    need(cover==Counter(E),"partition")
    if not cuts:
        return
    tests=0
    for k in range(4):
        for U in combinations(V,k):
            need(reachable(A,V-set(U)),"vertex cut")
            tests+=1
    triples=[frozenset([v,x,y]) for v in range(n) for x,y in combinations(sorted(A[v]),2)]
    need(len(set(triples))==len(triples)==198,"three-site trees")
    flows=0
    for S,T in combinations(triples,2):
        if S.isdisjoint(T):
            eight(A,S,T)
            flows+=1
    print("order",n,"edges",len(E),"vertex tests",tests,"flows",flows)
    print("cycle rank",mu,"disjoint weights 2 + 2, cycle lengths",lengths)

def controls(obj):
    for number in range(4):
        x=deepcopy(obj)
        if number==0:
            x["edges"].append(x["edges"][0])
        elif number==1:
            x["sets"][1][0]=x["sets"][0][0]
        elif number==2:
            x["layers"][0][0][0]=x["layers"][0][0][1]
        else:
            x["layers"][1].pop()
        try:
            read(x,False)
        except ValueError as e:
            need(str(e)==["simple","disjoint sets","simple even cycle","partition"][number],"control")
        else:
            raise ValueError("accepted invalid record")
    # Two triangles joined by one edge test rejection of a small cut.
    toy=[{1,2},{0,2},{0,1,3},{2,4,5},{3,5},{3,4}]
    try:
        eight(toy,{0,1,2},{3,4,5})
    except ValueError as e:
        need(e.args[0][0]=="cut","flow control")
    else:
        raise ValueError("small cut accepted")
    print("five negative controls passed")

if __name__=="__main__":
    src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("graph33.json")
    data=json.loads(src.read_text())
    read(data)
    controls(data)
