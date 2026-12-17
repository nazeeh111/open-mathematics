"""Check an explicit dual bound on all strong powers of the fixed row graph.

A nontrivial clique has a price given as a signed sum of vertex prices.
The remaining vertices receive their own singleton cliques. No LP solver,
graph search or numerical estimate of a root is an input to the comparison.
"""
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify import DATA, Grammar, check, read

WIDTH=(40,80,55)*2


def check_cover(g,recipe,certificate,cover):
    port={x:g.tokens.index(x) for x in g.tokens}
    rows={tuple(port[x] for x in row[:3]+row[-3:]) for row in g.final}
    check(len(rows)==625,'base')
    for change in recipe.values():
        rows.update(map(tuple,change))
    rows=sorted(rows)
    n=len(rows)
    check(n==668,'pool size')
    price=[]
    for row in rows:
        h,v=0,1
        for i,w in zip(row,WIDTH,strict=True):
            if i==-1:
                h+=w
            else:
                check(type(i)==int and 0<=i<len(g.tokens) and g.widths[g.tokens[i]]==w,'label')
                v*=g.weights[g.tokens[i]]
        check(v>0 and 0<=h<=175,'row mass')
        price.append((h,v))

    poly=certificate['result']['renewal']
    top={int(h):int(z) for h,z in poly['coefficients'].items()}
    b=10**36
    u=int(poly['lower'].replace('.',''))
    def margin(t):
        return sum(m*t**h*b**(350-h) for h,m in top.items())-t**350
    check(0<u and margin(u)>0>margin(u+1),'isolating interval')
    interval={h:(u**h*b**(175-h),(u+1)**h*b**(175-h)) for h,v in price}
    def lower(p):
        return sum(c*interval[h][int(c<0)] for h,c in p.items())
    budget=Counter()
    received=[Counter() for _ in rows]
    seen=set()
    sizes=Counter()
    for clique,terms in cover:
        check(isinstance(clique,list) and len(clique)>=2 and clique==sorted(set(clique)) and
              all(type(t)==int and 0<=t<n for t in clique),'bad clique')
        for i,j in combinations(clique,2):
            check(all(a<0 or b<0 or not g.apart(g.tokens[a],g.tokens[b])
                      for a,b in zip(rows[i],rows[j],strict=True)),'clique contains a separating pair')
        # Counter.update performs integer addition including negative entries.
        p=Counter()
        for r,c in terms:
            check(type(r)==type(c)==int and 0<=r<n and abs(c)==1,'invalid signed term')
            h,m=price[r]
            p[h]+=c*m
        check(lower(p)>=0,'negative price')
        for i in clique:received[i].update(p)
        budget.update(p)
        seen.update(clique)
        sizes[len(clique)]+=1
    for i,(h,m) in enumerate(price):
        if i not in seen:
            sizes[1]+=1
            budget[h]+=m
            received[i][h]+=m
        received[i][h]-=m
        check(lower(received[i])>=0,'underpayment at vertex '+str(i))
    check(budget==Counter(top),'wrong total polynomial')
    print('PASS clique cover',dict(sorted(sizes.items())),sum(sizes.values()),
          'cliques over',n,'vertices',flush=True)


if __name__=='__main__':
    doc=read(DATA/'code.json.gz')
    g=Grammar(read(DATA/'verified.json')['side_counts'],doc['switches'],
              doc['variants'],doc['links'],doc['copies'])
    check_cover(g,read(DATA.parent/'search/pool.json'),read(DATA/'templates.json'),
                read(DATA/'cover.json'))
