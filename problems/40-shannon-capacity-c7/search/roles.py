"""Find individual replacements of side-code parts by ordinary parities.

The network uses single-position constraints and weights evaluated before
all edits. A proposal must be accepted again by the full grammar checker.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path
import argparse

from refine import read, expand, side
from mix import independent
from replay import compress
from verify import Grammar, check, root_floor


def propose(sides, slot=6):
    g=Grammar(sides)
    weight=g.weights
    position=defaultdict(int)
    tokens=set()
    for parent in g.layout['parents']:
        for suffix in g.layout['templates'][parent[-1]]:
            term=parent[:-1]+g.layout['tail_triples'][suffix]
            root=term[slot]
            tokens.add(root)
            position[root]+=prod(weight[g.tokens[x]] for j,x in enumerate(term) if j!=slot)
    for i in tokens:
        check(all(p[slot]==g.tokens[i] or g.tokens[i] not in p for p in g.final),
              'token in two positions')

    @cache
    def contains(x):
        if x in g.leaves:
            return g.leaves[x][0]!='base'
        return any(contains(t) for row in g.rows[x] for t in row)

    nodes=[]
    factors={}
    kinds={}
    costs={}
    def branch(x,address,mult):
        if not contains(x):
            return None
        i=len(nodes)
        branches=[]
        nodes.append((x,branches))
        if x in g.leaves:
            kind,key=g.leaves[x]
            k=int(key)
            delta=(367**k+(1 if kind=='inside' else -1)*277**k)//2-weight[x]
            check((delta>0)==(kind=='outside') and delta!=0,'unexpected sign')
            factors[i]=address
            kinds[i]=kind
            costs[i]=mult*delta
        else:
            for a,row in enumerate(g.rows[x]):
                mass=mult*prod(weight[t] for t in row)
                branches.append([branch(y,address+[a,b],mass//weight[y])
                                 for b,y in enumerate(row)])
        return i

    roots=[branch(g.tokens[i],[i],position[i]) for i in sorted(tokens,key=g.tokens.__getitem__)]
    edges=set()

    @cache
    def constrain(i,j):
        x,left=nodes[i]
        y,right=nodes[j]
        if not left or not right:
            check(i in factors and j in factors and kinds[i]!=kinds[j],'unpaired leaves')
            edges.add((i,j) if kinds[i]=='outside' else (j,i))
            return
        for a,u in enumerate(g.rows[x]):
            for b,v in enumerate(g.rows[y]):
                if i==j and a<=b:
                    continue
                witness=[c for c,(s,t) in enumerate(zip(u,v,strict=True)) if g.apart(s,t)]
                check(witness,'missing separation')
                if len(witness)==1:
                    c=witness[0]
                    p,q=left[a][c],right[b][c]
                    if p is not None and q is not None:
                        constrain(min(p,q),max(p,q))

    for i,(_,children) in enumerate(nodes):
        if children:
            constrain(i,i)
    for i,j in combinations((x for x in roots if x is not None),2):
        if g.apart(nodes[i][0],nodes[j][0]):
            constrain(i,j)
    zeros=[i for i in factors if kinds[i]=='outside']
    ones=[i for i in factors if kinds[i]=='inside']
    rev={j:k for k,j in enumerate(ones)}
    to=defaultdict(list)
    for i,j in sorted(edges):
        to[i].append(rev[j])
    take,keep=independent([to[i] for i in zeros],[costs[i] for i in zeros],
                          [-costs[i] for i in ones])
    selected={zeros[i] for i in take}|(set(ones)-{ones[i] for i in keep})
    check(all(i not in selected or j in selected for i,j in edges),'closure')
    proposal=[factors[i] for i in sorted(selected)]
    new=Grammar(sides,proposal)
    predicted=sum(costs[x] for x in selected)
    print('occurrences',len(factors),'edges',len(edges),'replacements',len(proposal),
          'linear prediction exact',new.mass-g.mass==predicted,flush=True)
    check(new.mass>g.mass,'no actual improvement')
    return proposal,g.mass,new.mass


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('base',type=Path)
    cli.add_argument('output',type=Path)
    args=cli.parse_args()
    data=read(args.base)
    check(not data.get('switches'),'expected the unswitched certificate')
    sides={'2':(134753,27512)}
    sides.update({k:side(v) for k,v in expand(data).items()})
    changes,start,total=propose(sides)
    check(start==int(data['M']),'unexpected input count')
    check(changes==read(Path(__file__).with_name('switches.json')),'replay differs')
    data.update(M=str(total),lower=root_floor(total),switches=changes)
    compress(args.output,data)
    print('candidate',data['lower'],flush=True)


if __name__=='__main__':
    main()
