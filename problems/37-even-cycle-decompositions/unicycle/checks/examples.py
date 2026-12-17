"""Verify both examples from the formulas, without importing the finder."""
from itertools import combinations
from pathlib import Path
import json

def need(condition):
    if not condition:
        raise ValueError("failed check")

def network(nodes, edges):
    a = {v:set() for v in nodes}
    for x,y in edges:
        need(x != y and y not in a[x])
        a[x].add(y)
        a[y].add(x)
    return a

def reaches(a,remove):
    seen = set()
    todo = [min(a.keys()-remove)]
    while todo:
        v = todo.pop()
        if v in seen:continue
        seen.add(v)
        todo.extend(a[v]-seen-remove)
    return seen == a.keys()-remove

def parity(a):
    c={}
    for v in a:
        if v in c:continue
        c[v]=0
        todo=[v]
        while todo:
            x=todo.pop()
            for y in a[x]:
                if y not in c:
                    c[y]=1-c[x]
                    todo.append(y)
                need(c[y]!=c[x])
    return c

def verify(row,n):
    k = {60:5,51:4}[n]
    u = n-5*k-5
    need(row["n"]==n)
    # U edges in order, followed by the blocks of T in increasing order.
    if u==30:
        b=[(v,(v+1)%30) for v in range(30)]
    else:
        b=[]
        for j in (0,8,16):
            b += [(24,j)] + [(v,v+1) for v in range(j,j+7)] + [(j+7,25)]
    attached=[[0],[1,2],[3,4],[1,5],[0,3],[2,4,5]]
    ext=[]
    for i in range(k):
        for j in range(6):
            t=u+i*6+j
            if j<5: ext.append((t,t+1))
            ext += [(t,k*z+i) for z in attached[j]]
    if k==4:
        ext += [(50,24),(50,25)]
    e=b+ext+[(u+6*i,u+6*((i+1)%5)) for i in range(5)]
    v=set(range(n))
    a = network(v,e)
    need(len(e)==2*n)
    for x in v:need(len(a[x])==4)
    for x,y in e:need(not a[x]&a[y])
    for j in range(3):
        for gone in combinations(range(n),j):need(reaches(a,set(gone)))
    U=set(range(u))
    T=v-U
    h=network(U,b)
    parity(h)
    need(reaches(h,set()) and all(reaches(h,{x}) for x in U))
    t=[(x,y) for x,y in e if {x,y}<=T]
    need(len(t)==len(T) and reaches(network(T,t),set()))
    W=set(row["shore"])
    need(set() < W < U and reaches(h,W) and reaches(h,U-W))
    # d_i is either empty or all odd-degree vertices of U. Hence no
    # even bond has an odd incidence to any of the five trees.
    d = {x for x in U if len(h[x])%2}
    for i in range(5):
        p={y for y in T if (y-u)//6==i}
        odd={x for x in U if len(a[x]&p)%2}
        need(odd==(d if i==4 else set()))
    flags=row['layers']
    need(len(flags)==len(e) and set(flags)==set('01'))
    counts=[]
    for label in '01':
        sub=[q for q,r in zip(e,flags) if r==label]
        z=network(v,sub)
        need(all(len(l)%2==0 for l in z.values()))
        parity(z)
        counts.append(len(sub))
    return counts

if __name__=="__main__":
    data=json.loads(Path(__file__).with_name('examples.json').read_text())
    need(len(data)==2)
    for row,n in zip(data,(60,51)):
        print(n,"vertices,",verify(row,n),"edges by layer, all checks passed")
