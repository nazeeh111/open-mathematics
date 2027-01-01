"""An independent exact sum over the binary cycle space of the actual small input graphs.
There are no cut slots, contour rules or angle weights in this calculation."""
from collections import Counter
from decimal import Decimal as D,localcontext
import csv,sys
from geometry import graph,CASES
def enumerate_masks(g,a,b):
    tree={a:0};edges={};queue=[a];non=[]
    masks=[0 for _ in g]; ids={p:i for i,p in enumerate(g)}
    for u in queue:
        for v in g[u]:
            if (v,u) in edges:continue
            bit=1<<len(edges)
            edges[u,v]=bit
            masks[ids[u]]|=bit;masks[ids[v]]|=bit
            if v not in tree:tree[v]=tree[u]^bit;queue.append(v)
            else:non.append(tree[u]^tree[v]^bit)
    assert len(tree)==len(g)
    assert len(non)<=22
    # A base a-b path XOR arbitrary fundamental cycles enumerates every
    # allowed subgraph once. Odd vertices have degree one in these cases.
    adjacent=[masks[ids[u]]|masks[ids[v]] for u,v in edges]
    out=Counter()
    for source in (0,1):
        bits=tree[b] if source else 0
        for z in range(1<<len(non)):
            if z:bits^=non[(z&-z).bit_length()-1]
            comp=0;remaining=bits
            while remaining:
                comp+=1
                frontier=remaining&-remaining
                while frontier:
                    edge=frontier&-frontier
                    remaining^=edge
                    frontier=(frontier|adjacent[edge.bit_length()-1])&remaining
            out[source,bits.bit_count(),comp-source]+=1
    return out
def evaluate(cnt,n,w=None):
    n=D(str(n))
    x=1/(D(2)+(D(2)-n).sqrt()).sqrt() if w is None else D(str(w))
    vals=[D(0)]*5
    for (s,e,c),multiplicity in cnt.items():
        if c and not n:continue
        v=multiplicity*x**e*(n**c if c else D(1))
        vals[s]+=v
        if s:vals[2]+=v*e;vals[3]+=v*e*e
        if s and c==0: vals[4]+=multiplicity
    return vals[0],vals[1],vals[2]/vals[1],vals[3]/vals[1]-(vals[2]/vals[1])**2,vals[4]
def check():
    data={(r['case'],float(r['n'])):r for file in ('polymer','loops') for r in csv.DictReader(open('results/'+file+'.csv')) if r['k']=='2'}
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case sector edges loops multiplicity'.split())
    with localcontext() as ctx:
        ctx.prec=64
        for c in CASES:
            g,a,b=graph(2,c)
            cnt=enumerate_masks(g,a,b)
            for key in sorted(cnt):out.writerow([c,*key,cnt[key]])
            for n in (0,.5,1,1.5,2):
                ref=data[c,n]
                V,T,L,S,paths=evaluate(cnt,n)
                for name,val in [('vacuum',V),('chord',T)]+([('open_length',L),('open_var',S)] if n==0 else []):
                    assert abs(D(ref[name])/val-1)<D('2e-12'),(c,n,name)
            print(c,'subgraphs in both sectors',sum(cnt.values()),'simple paths',int(paths),file=sys.stderr)
if __name__=='__main__':check()
