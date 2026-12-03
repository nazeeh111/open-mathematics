"""Rank the transition equations of nonlinear nine-label supports modulo seven."""
from itertools import combinations, product
from collections import defaultdict,Counter
from functools import lru_cache
from graph_grid import T_PARAMS, TERNARY, word, edge_map, edge
from graph_label_components import difference

points=list(product(range(3),repeat=2))
base=[word(T_PARAMS,w,3) for w in points]
offset=(0,0,0,0,1,1,2,2)
graph=edge_map(TERNARY)

@lru_cache(None)
def rows(delta,side):
    outside=[i for i in range(8) if i not in side]
    result=[]
    for x in product(range(3),repeat=4):
        if all((delta[j]+sum(edge(graph,i,j)*v for i,v in zip(side,x)))%3==0 for j in outside):
            result.append(tuple(dict(zip(side,x)).get(i,0) for i in range(8)))
    return result

def rank(rows7):
    pivots={}
    for v in rows7:
        v=list(v)
        for i in sorted(pivots):
            if v[i]:
                a=v[i]
                v=[(x-a*y)%7 for x,y in zip(v,pivots[i])]
        if any(v):
            i=next(i for i,a in enumerate(v) if a)
            pivots[i]=[x*pow(v[i],-1,7)%7 for x in v]
    return len(pivots)

def test(values):
    labels=[tuple((a+k*b)%3 for a,b in zip(t,offset)) for t,k in zip(base,values)]
    groups=defaultdict(list)
    for a in labels:
        for b in labels:
            if a!=b:groups[difference(a,b)].append(b)
    cuts=list(combinations(range(8),4))
    data={}
    for d,bs in groups.items():
        data[d]={s:{tuple(pow(2,sum(a*b for a,b in zip(x,t))%3,7) for t in bs)
                      for x in rows(d,s)} for s in cuts}
    deficits=[]
    for pair in combinations(range(8),2):
        containing=[s for s in cuts if set(pair)<=set(s)]
        deficits.append(sum(len(bs)-rank(set.union(*(data[d][s] for s in containing)))
                            for d,bs in groups.items()))
    return Counter(deficits)

if __name__=='__main__':
    counts=Counter()
    for a,b,c,d,e in product(range(3),repeat=5):
        values=[a*x*x+b*x*y+c*y*y+d*x+e*y for x,y in points]
        complete=test(values)[0]==28
        nondegenerate=(a*c-b*b)%3!=0
        counts[nondegenerate,complete]+=1
    assert counts=={(True,True):162,(False,False):81}
    print(counts)
