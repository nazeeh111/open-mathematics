"""Second enumeration for the restricted theorem.

Use ordinary include/exclude recursion with a pending domination test,
and price only the changes relative to the proposed solutions. The
underlying dictionary and its conservative separation rule are part of
the definition of this graph. No saved state or solver is used.
"""
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify import Grammar, DATA, read, check


def run():
    doc=read(DATA/'code.json.gz')
    g=Grammar(read(DATA/'verified.json')['side_counts'],doc['switches'],
              doc['variants'],doc['links'],doc['copies'])
    rows=sorted(set(r[:3]+r[-3:] for r in g.final))
    widths=[40,80,55]*2
    def unpack(r):
        return tuple(g.tokens[t] if t>=0 else -w for t,w in zip(r,widths,strict=True))
    for group in read(DATA.parent/'search/pool.json').values():
        rows.extend(unpack(r) for r in group)
    check(len(rows)==len(set(rows))==668,'pool')
    first=read(DATA/'direct.json')
    second=read(DATA/'templates.json')
    basis=[{rows.index(unpack(r)) for r in a['instructions']['rows']} for a in (first,second)]
    n=len(rows)
    neigh=[{x} for x in range(n)]
    for (i,r),(j,s) in combinations(enumerate(rows),2):
        if all(x<0 or y<0 or not g.apart(x,y) for x,y in zip(r,s,strict=True)):
            neigh[i].add(j)
            neigh[j].add(i)
    check(sum(len(z)-1 for z in neigh)==2*579,'edges')
    for base in basis:
        check(all(neigh[i]&base=={i} for i in base),'independence')
    b=10**36
    q=int(second['result']['renewal']['lower'].replace('.',''))
    h=[sum(-t for t in r if t<0) for r in rows]
    count=[prod(g.weights[t] for t in r if t>=0) for r in rows]
    J={int(k):int(v) for k,v in first['result']['fillers'].items()}
    J[0]=1
    # Cancel common terms first. Compare the remaining positive terms at
    # the lower endpoint with the remaining costs at the upper endpoint.
    p=[count[i]*J[h[i]] for i in range(n)]
    low=[count[i]*q**h[i]*b**(175-h[i]) for i in range(n)]
    high=[count[i]*(q+1)**h[i]*b**(175-h[i]) for i in range(n)]
    unseen=set(range(n))
    totals=Counter()
    while unseen:
        group={unseen.pop()}
        previous=None
        while group!=previous:
            previous=group
            group=set.union(*(neigh[v] for v in previous))
        unseen-=group
        totals['components']+=1
        direct,best=[s&group for s in basis]
        def branch(candidates,pending,taken):
            # An excluded vertex must eventually be dominated. The pending
            # set contains those still lacking a chosen neighbor.
            totals['visited']+=1
            if any(not (neigh[i]&candidates) for i in pending):
                return
            if not candidates:
                check(not pending,'maximality')
                totals['maximal sets']+=1
                check(sum(p[i] for i in taken)<=sum(p[i] for i in direct),'direct optimum')
                check(sum(low[i] for i in best-taken)>=sum(high[i] for i in taken-best),
                      'recursive optimum')
                return
            k=max(sorted(candidates),key=lambda i:len(neigh[i]&candidates))
            branch(candidates-neigh[k],pending-neigh[k],taken|{k})
            branch(candidates-{k},pending|{k},taken)
        branch(group,set(),set())
        totals['largest']=max(totals['largest'],len(group))
    check(totals['maximal sets']==4447 and totals['components']==339 and
          totals['largest']==29,'enumeration totals')
    print('PASS include/exclude with domination',dict(totals))


if __name__=='__main__':
    run()
