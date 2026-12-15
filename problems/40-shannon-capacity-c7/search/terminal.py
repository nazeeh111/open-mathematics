"""Refine individual terminal slots by their distinct neighboring classes.

The placement objective is linearized at the original arrangement. Its
maximizer is a proposal. The final calculation checks all simultaneous
products, including those with several potential separating positions.
"""
from collections import defaultdict
from hashlib import sha256
from math import prod
from pathlib import Path
import argparse

from roles import occurrences
from mix import independent
from refine import read, expand, side
from replay import compress
from verify import Grammar, check, root_floor


def classes(g, order, slot, depth):
    # A pair of terminal rows is joined if every other coordinate
    # is still a possible contact in the unmodified construction.
    masks=[]
    for d,col in enumerate(zip(*order,strict=True)):
        if d==slot:
            continue
        positions=defaultdict(int)
        for i,t in enumerate(col):
            positions[t] |= 1<<i
        masks.append({t:sum(bits for s,bits in positions.items()
                            if not g.apart(g.tokens[s],g.tokens[t])) for t in positions})
    adjacent=[]
    tags=[row[slot] for row in order]
    for i,row in enumerate(order):
        hits=-1
        for m,v in zip(masks,row[:slot]+row[slot+1:],strict=True):
            hits &= m[v]
        check(hits>>i&1,'missing diagonal')
        hits ^= 1<<i
        neighbors=[]
        while hits:
            low=hits&-hits
            neighbors.append(low.bit_length()-1)
            hits ^= low
        adjacent.append(neighbors)

    # The order of first occurrence numbers each partition. Multiplicities
    # of neighbor classes are deliberately ignored.
    colors=tags
    for _ in range(depth):
        ids={}
        colors=[ids.setdefault((t,tuple(sorted({colors[j] for j in nb}))),len(ids))
                for t,nb in zip(tags,adjacent,strict=True)]
    groups=[(t,set()) for t,_ in ids]
    for i,nb in enumerate(adjacent):
        groups[colors[i]][1].update(colors[j] for j in nb)
    return colors,groups


def levels(sides,k):
    keys=[str(k)]
    if str(k)+',alt' in sides:
        keys.append(str(k)+',alt')
    choices=[(sides[key][1],sides[key][0]-sides[key][1],key) for key in keys]
    choices.append(((367**k-277**k)//2,(367**k+277**k)//2,None))
    return choices


def plan(sides,slot,depth):
    original={key:v for key,v in sides.items() if ',' not in key}
    g,paths,kinds,_,edges,widths,multiples=occurrences(original,[slot])
    layout=g.layout
    order=[p[:-1]+layout['tail_triples'][j]
           for p in layout['parents'] for j in layout['templates'][p[-1]]]
    colors,groups=classes(g,order,slot,depth)
    uses=defaultdict(list)
    for h,(token,nb) in enumerate(groups):
        uses[token].append(h)
    weight=[0]*len(groups)
    for row,c in zip(order,colors,strict=True):
        weight[c]+=prod(g.weights[g.tokens[x]] for i,x in enumerate(row) if i!=slot)
    totals={tok:sum(weight[t] for t in ix) for tok,ix in uses.items()}
    chosen=[{} for _ in groups]
    for k in sorted(set(widths.values())):
        left,right=[],[]
        labels={}
        for p,path in paths.items():
            if widths[p]!=k:
                continue
            context,rem=divmod(multiples[p],totals[path[0]])
            check(rem==0,'context factorization')
            dest=left if kinds[p]=='outside' else right
            for h in uses[path[0]]:
                labels[p,h]=len(dest)
                dest.append((p,h,weight[h]*context))
        required=[[] for _ in left]
        for u,v in sorted(edges):
            if widths[u]!=k:
                continue
            check(widths[v]==k,'different widths')
            a,b=paths[u][0],paths[v][0]
            for i in uses[a]:
                reach=required[labels[u,i]]
                if a==b:
                    reach.append(labels[v,i])
                else:
                    reach.extend(labels[v,j] for j in groups[i][1] if groups[j][0]==b)
        choices=levels(sides,k)
        prior=None
        for (x,y,_),(a,b,name) in zip(choices,choices[1:]):
            check(a>x and b<y,'orientation of the cut')
            take,leave=independent(required,[(a-x)*w for _,_,w in left],
                                   [(y-b)*w for _,_,w in right])
            new_left=set(take)
            new_right=set(range(len(right)))-set(leave)
            check(all(j in new_right for i in new_left for j in required[i]),'cut')
            if prior:
                check(new_left<=prior[0] and new_right<=prior[1],'inconsistent levels')
            prior=new_left,new_right
            for vertices,selected in [(left,new_left),(right,new_right)]:
                for index in selected:
                    p,h,_=vertices[index]
                    chosen[h][p]=name
    instructions=[[[paths[p][1:],tag] for p,tag in sorted(z.items())] for z in chosen]
    return {'colors':colors,'groups':[[t,v] for (t,_),v in zip(groups,instructions,strict=True)]}


def copies(g, source, slot, proposal):
    values=[g.substitute(source[t],marks) for t,marks in proposal['groups']]
    used={}
    for row,h in enumerate(proposal['colors']):
        token,marks=proposal['groups'][h]
        state=values[h]
        check(g.final[row][slot]==g.tokens[token],'slot mapping')
        if state!=g.tokens[token]:
            used.setdefault((token,state),[token,slot,marks,[]])[-1].append(row)
    return list(used.values())


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('source',type=Path)
    cli.add_argument('cache',type=Path)
    cli.add_argument('output',type=Path)
    args=cli.parse_args()
    doc=read(args.source)
    check(doc.get('links') and 'copies' not in doc,'expected directed comparisons')
    sides={'2':(134753,27512)}
    sides.update({k:side(rows) for k,rows in expand(doc).items()})
    settings=doc['switches'],doc['variants'],doc['links']
    g=Grammar(sides,*settings)
    source=g.ports()
    check(g.mass==int(doc['M']),'wrong initial size')
    root=Path(__file__).resolve().parent
    signature=sha256(args.source.read_bytes())
    for file in ('terminal.py','roles.py','mix.py','refine.py','../verify.py'):
        signature.update((root/file).read_bytes())
    args.cache.mkdir(parents=True,exist_ok=True)
    edits=[]
    for slot,depth in [(0,6),(3,4),(7,4),(2,3),(1,2)]:
        key=signature.hexdigest()+f'-{slot}-{depth}'
        output=args.cache/(key+'.json.gz')
        if not output.is_file():
            fresh=plan(sides,slot,depth)
            tmp=output.with_suffix('.partial')
            compress(tmp,fresh)
            tmp.replace(output)
        proposal=read(output)
        change=copies(g,source,slot,proposal)
        print('position',slot,'rounds',depth,'classes',len(proposal['groups']),
              'new tokens',len(change),'changed entries',sum(len(x[3]) for x in change),
              flush=True)
        edits.extend(change)
    final=Grammar(sides,*settings,edits)
    check(final.mass>g.mass,'no net gain')
    doc.update(copies=edits,M=str(final.mass),lower=root_floor(final.mass))
    compress(args.output,doc)
    print('candidate',doc['lower'],flush=True)


if __name__=='__main__':
    main()
