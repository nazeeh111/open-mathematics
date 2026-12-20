"""Generate a positive example for which the bound on square weights is tight."""
import json
import random

def graph():
    edges=set()
    def add(u,v):
        e=tuple(sorted((u,v)))
        if e in edges or u==v:
            raise ValueError(e)
        edges.add(e)
    for t in range(4):
        add(t,(t+1)%4)
    for i in range(2):
        a=4+8*i
        for t in range(4):
            add(t,a+t)
            add(a+4+t,20+2*i+t//2)
            for r in range(4):
                if t!=r:
                    add(a+t,a+4+r)
    omit={(0,4),(1,4),(2,0),(2,1),(3,2),(3,3)}
    for i in range(4):
        for j in range(5):
            if (i,j) not in omit:
                add(24+i,28+j)
    for f,pair in enumerate(((26,27),(28,29),(30,32),(31,32))):
        for u in pair:
            add(20+f,u)
    return sorted(edges)

def basis(edges):
    # Add the edges in lexicographic order and close the chords in a forest.
    T=[[] for _ in range(33)]
    result=[]
    for i,(a,b) in enumerate(edges):
        todo=[(a,-1,1<<i)]
        while todo:
            v,prev,mask=todo.pop()
            if v==b:
                result.append(mask)
                break
            todo.extend((u,v,mask^(1<<k)) for u,k in T[v] if u!=prev)
        else:
            T[a].append((b,i))
            T[b].append((a,i))
    return result

def cycles(edges):
    A=[set() for i in range(33)]
    for u,v in edges:
        A[u].add(v)
        A[v].add(u)
    colours={}
    for i in range(33):
        if i in colours:
            continue
        colours[i]=0
        stack=[i]
        while stack:
            u=stack.pop()
            for v in A[u]:
                if v in colours:
                    if colours[v]==colours[u]:
                        return None
                else:
                    colours[v]=1-colours[u]
                    stack.append(v)
    paths=[]
    for u in range(33):
        while A[u]:
            path=[u]
            while True:
                v=path[-1]
                w=min(A[v]-set(path[-2:-1]))
                if w in path:
                    break
                path.append(w)
            p=path[path.index(w):]
            for v,t in zip(p,p[1:]+p[:1]):
                A[v].remove(t)
                A[t].remove(v)
            paths.append(p)
    return sorted(paths)

def emit():
    E=graph()
    B=basis(E)
    assert len(E)==66 and len(B)==34
    rng=random.Random(734713)
    for _ in range(10000):
        value=rng.getrandbits(len(B))
        mask=0
        for j,word in enumerate(B):
            if value>>j & 1:
                mask^=word
        a=cycles([e for i,e in enumerate(E) if mask>>i & 1])
        if a is not None:
            b=cycles([e for i,e in enumerate(E) if not (mask>>i & 1)])
            if b is not None:
                return {"vertices":33,"edges":E,"square":[0,1,2,3],
                        "sets":[list(range(4,12)),list(range(12,20))],"layers":[a,b]}
    raise RuntimeError("No positive witness in the sample")

if __name__=="__main__":
    print(json.dumps(emit(),separators=(",",":")))
