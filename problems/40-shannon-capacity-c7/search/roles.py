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


def occurrences(sides, slots):
    g=Grammar(sides)
    weight=g.weights
    position=defaultdict(int)
    tokens=set()
    uses=defaultdict(set)
    for parent in g.layout['parents']:
        for suffix in g.layout['templates'][parent[-1]]:
            term=parent[:-1]+g.layout['tail_triples'][suffix]
            for slot in slots:
                token=term[slot]
                tokens.add(token)
                uses[token].add(slot)
                position[token]+=prod(weight[g.tokens[x]] for j,x in enumerate(term) if j!=slot)

    @cache
    def contains(x):
        if x in g.leaves:
            return g.leaves[x][0]!='base'
        return any(contains(t) for row in g.rows[x] for t in row)

    nodes=[]
    factors={}
    kinds={}
    costs={}
    widths={}
    multiples={}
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
            widths[i]=k
            multiples[i]=mult
            kinds[i]=kind
            costs[i]=mult*delta
        else:
            for a,row in enumerate(g.rows[x]):
                mass=mult*prod(weight[t] for t in row)
                branches.append([branch(y,address+[a,b],mass//weight[y])
                                 for b,y in enumerate(row)])
        return i

    roots={i:branch(g.tokens[i],[i],position[i]) for i in sorted(tokens,key=g.tokens.__getitem__)}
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
    for u,v in combinations(roots,2):
        i,j=roots[u],roots[v]
        if i is not None and j is not None and uses[u]&uses[v] and g.apart(nodes[i][0],nodes[j][0]):
            constrain(i,j)
    return g,factors,kinds,costs,edges,widths,multiples


def propose(sides, slot=6):
    g,factors,kinds,costs,edges,widths,multiples=occurrences(sides,[slot])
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


def place(sides, switches, candidates):
    """Choose entire connected components of the comparison graph."""
    g,paths,kinds,_,edges,widths,multiples=occurrences(sides,range(10))
    excluded={tuple(p) for p in switches}
    remaining={i for i in paths if tuple(paths[i]) not in excluded}
    check(len(remaining)+len(excluded)==len(paths),'missing switch')
    near=defaultdict(list)
    for a,b in sorted(edges):
        if a in remaining and b in remaining:
            near[a].append(b)
            near[b].append(a)
    choices=defaultdict(list)
    improvements=[]
    while remaining:
        u=min(remaining)
        remaining.remove(u)
        component=[u]
        for i in component:
            for v in near[i]:
                if v in remaining:
                    remaining.remove(v)
                    component.append(v)
        width=widths[u]
        check(all(widths[i]==width for i in component),'width mismatch')
        j,q=sides[str(width)]
        x=sum(multiples[i] for i in component if kinds[i]=='outside')
        y=sum(multiples[i] for i in component if kinds[i]=='inside')
        bids=[(0,'')]
        for name,(a,b) in candidates.items():
            if name.split(',')[0]==str(width):
                bids.append(((b-q)*(x-y)+(a-j)*y,name))
        score,key=max(bids)
        if score>0:
            choices[key].extend(paths[i] for i in component)
            improvements.append((key,len(component)))
    print('occurrences',len(paths),'implications',len(edges),'components',improvements,flush=True)
    return {key:sorted(value) for key,value in choices.items()}


def forward(sides,switches,candidates):
    """Find a closed set of occurrences under the directed comparisons."""
    g,paths,kinds,_,edges,widths,multiples=occurrences(sides,range(10))
    excluded={tuple(p) for p in switches}
    switched={i for i,p in paths.items() if tuple(p) in excluded}
    check(len(switched)==len(excluded),'missing switch')
    check(all(i not in switched or j in switched for i,j in edges),'ordinary closure')
    candidates_by_width={int(key.split(',')[0]):key for key in candidates}
    remaining=[i for i in paths if widths[i] in candidates_by_width and i not in switched]
    def name(i):
        return candidates_by_width[widths[i]]
    def difference(i):
        j,q=sides[str(widths[i])]
        n,t=candidates[name(i)]
        if kinds[i]=='outside':
            return (t-q)*multiples[i]
        return ((j-q)-(n-t))*multiples[i]
    left=[i for i in remaining if kinds[i]=='outside']
    right=[i for i in remaining if kinds[i]=='inside']
    check(len(left)+len(right)==len(remaining) and
          all(difference(i)>0 for i in remaining),'wrong advantage')
    old_to_new={i:u for u,i in enumerate(right)}
    induced=defaultdict(list)
    for i,j in sorted(edges):
        check(widths[i]==widths[j],'mixed widths')
        if j in old_to_new and i not in switched:
            induced[i].append(old_to_new[j])
    take,stay=independent([induced[i] for i in left],
                          [difference(i) for i in left],[difference(i) for i in right])
    selected={left[p] for p in take}|(set(right)-{right[p] for p in stay})
    check(all(i not in selected or j in selected or j in switched for i,j in edges),
          'uncovered implication')
    chosen=defaultdict(list)
    for i in selected:
        chosen[name(i)].append(paths[i])
    print('eligible',len(remaining),'implications',sum(map(len,induced.values())),
          'substitutions',len(selected),flush=True)
    return {key:sorted(chosen[key]) for key in sorted(chosen)}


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
