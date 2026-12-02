"""Minimum weighted valuation-class cover for the split cyclotomic 4p case."""
from collections import Counter, deque
from itertools import product
import argparse
import sys
from pathlib import Path
from math import isqrt
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from even_factors import factors_squarefree
from golay_support import star


def div_count(p,e,a,b):
    if e>3 or max(a,b)>4:return 0
    w=4*p-(e+(p-1)//2*(a+b))
    if w<2 or (w%2 and e==3):return 0
    return 1<<((w+1)//2-1)


def weight(p,node):
    e,a,b=node
    return sum((-1)**(x+y+z)*div_count(p,e+x,a+y,b+z)
               for x,y,z in product((0,1),repeat=3))


def min_cover(nodes,edges,weights):
    """Integral min-cut with an equality certificate from edge packing."""
    source='start';sink='end'
    cap={};adj={v:set() for v in [source,sink,*nodes]}
    def add(u,v,w):
        cap[u,v]=w;cap[v,u]=0
        adj[u].add(v);adj[v].add(u)
    for v in nodes:
        if v[0]==1:add(source,v,weights[v])
        else:add(v,sink,weights[v])
    inf=sum(weights.values())+1
    for u,v in edges:add(u,v,inf)
    original=dict(cap);flow=0
    while True:
        parent={source:None};todo=deque([source])
        while todo and sink not in parent:
            u=todo.popleft()
            for v in adj[u]:
                if v not in parent and cap[u,v]:
                    parent[v]=u;todo.append(v)
        if sink not in parent:break
        path=[];v=sink
        while v!=source:
            u=parent[v];path.append((u,v));v=u
        f=min(cap[pair] for pair in path);flow+=f
        for u,v in path:cap[u,v]-=f;cap[v,u]+=f
    cover={v for v in nodes if (v[0]==1)!=(v in parent)}
    loads=Counter();packed=0
    for u,v in edges:
        assert u in cover or v in cover
        t=original[u,v]-cap[u,v];assert t>=0
        loads[u]+=t;loads[v]+=t;packed+=t
    assert all(k<=weights[v] for v,k in loads.items())
    assert packed==flow==sum(weights[v] for v in cover)
    return cover,flow


def compute(p):
    assert p%4==1 and p>2
    fac=sorted(factors_squarefree((1<<p)-1))
    assert len(fac)==2 and all(f.bit_length()-1==(p-1)//2 and f==star(f,f.bit_length()) for f in fac)
    assert all(p%k for k in range(2,isqrt(p)+1))
    nodes=[(e,a,b) for e,a,b in product((1,2),range(5),range(5)) if weight(p,(e,a,b))>0]
    weights={v:weight(p,v) for v in nodes}
    assert sum(weights.values())==2**(2*p-1)
    edges=[(u,v) for u in nodes for v in nodes if u[0]==1 and v[0]==2
           and u[1]+v[1]>=4 and u[2]+v[2]>=4]
    central=lambda u,v:min(*u[1:],*v[1:])>=2
    cover,noncentral_cost=min_cover(nodes,[z for z in edges if not central(*z)],weights)
    needed=[(u,v) for u,v in edges if not u[1:]==v[1:]==(2,2)]
    cover,cost=min_cover(nodes,needed,weights)
    explicit={v for v in nodes if sum(v[1:])>4 or
              (sum(v[1:])==4 and v[1:]!=(2,2) and v[0]==2)}
    assert all(u in explicit or v in explicit for u,v in needed)
    assert cost==sum(weights[v] for v in explicit)==noncentral_cost
    cover=explicit
    # A single cyclotomic factor of the repeated half has degree (p-1)/2.
    delta=(p-1)//2
    central_cost=sum(1<<min(delta*(a+b)//2,p-delta*(a+b)//2-1)
                     for a,b in product(range(3),repeat=2) if a+b>0)
    print('factor masks',list(map(hex,fac)),'noncentral optimum',cost,'central template bound',central_cost)
    for v in sorted(cover):print(v,weights[v])
    print('total sufficient choices',cost)
    assert all(weight(p,(e,a,b))>=0 for e,a,b in product(range(4),range(5),range(5)))
    return cost,central_cost,cover


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('p',nargs='?',type=int,default=41)
    compute(cli.parse_args().p)
