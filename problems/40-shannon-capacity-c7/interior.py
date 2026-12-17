"""Verify a renewal rule with free blocks inside the constituent tokens.

The 419 starting rows are read from templates.json. An instruction gives
a column, token, paths within that token, and the rows where it is changed.
We replace a marked inside part by one all-free template and a marked
outside part by the empty set. Every new union, including the final one,
must have separating witnesses in its new form.
"""
from collections import Counter, defaultdict
from functools import cache
from math import comb
import json
from verify import DATA, check, read, verify, unpack
from renewal import TRIPLE, WIDTH, certify, scaled, verify_both, ordinary


def compose(g,rows,instructions):
    check(len(rows)==419 and isinstance(instructions,list) and instructions,'input dimensions')
    g.inner_free={}
    g.inner_changed=set()
    start=g.union([(g.gadgets[0][t],) for t in 'NAD'],(5,))

    @cache
    def star(width):
        check(0<width<WIDTH and width%5==0,'star width')
        k=width//5
        part=g.union([(start,)*k],(5,)*k)
        check(g.weights[part]==367**k,'preliminary filler')
        node=g.leaf('stars',str(width),width,g.weights[part])
        g.inner_free[node]=part
        return node

    @cache
    def rewrite(t,paths):
        if not paths:
            return t
        if t in g.leaves:
            kind,_=g.leaves[t]
            check(paths==((),) and kind in ('inside','outside'),'illegal endpoint')
            return star(g.widths[t]) if kind=='inside' else None
        parts=g.rows[t]
        children=defaultdict(list)
        for path in paths:
            check(len(path)>=2,'unfinished address')
            i,j=path[:2]
            check(0<=i<len(parts) and 0<=j<len(parts[i]),'address range')
            children[i,j].append(path[2:])
        selected=[]
        for i,r in enumerate(parts):
            candidate=tuple(rewrite(z,tuple(children[i,j])) for j,z in enumerate(r))
            if None not in candidate:
                selected.append(candidate)
        if not selected:
            return None
        key=g.union(selected,tuple(g.widths[z] for z in selected[0]))
        g.inner_changed.add(key)
        return key

    original=[]
    for r in rows:
        check(len(r)==6,'template arity')
        original.append([star(w) if t==-1 else g.tokens[t] for w,t in zip(TRIPLE*2,r,strict=True)])
    changed=set()
    counts=Counter()
    for col,token,paths,targets in instructions:
        check(type(col)==type(token)==int and 0<=col<6 and 0<=token<len(g.tokens),'input token')
        check(isinstance(paths,list) and isinstance(targets,list) and paths and targets,'empty edit')
        check(all(isinstance(p,list) and p and len(p)%2==0 and
                  all(type(x)==int and x>=0 for x in p) for p in paths),'path syntax')
        ops=tuple(sorted(map(tuple,paths)))
        check(len(set(ops))==len(ops),'duplicate path')
        v=rewrite(g.tokens[token],ops)
        check(v is not None and g.widths[v]==(TRIPLE*2)[col],'changed cell')
        counts['paths']+=len(ops)
        for i in targets:
            check(type(i)==int and 0<=i<len(rows) and rows[i][col]==token and
                  (i,col) not in changed,'addressed cell')
            changed.add((i,col))
            original[i][col]=v
            counts['uses']+=len(ops)
    final=list(map(tuple,original))
    total=g.union(final,TRIPLE*2)
    g.interior_rows=final
    g.interior_root=total
    counts['cells']=len(changed)
    counts['changed_rows']=len(set(i for i,j in changed))
    return dict(counts)


def polynomials(g):
    @cache
    def polynomial(t):
        if t in g.inner_free:
            return {g.widths[t]:1}
        if t not in g.inner_changed and t!=g.interior_root:
            return {0:g.weights[t]}
        result=Counter()
        for r in g.rows[t]:
            accum={0:1}
            for u in r:
                tmp=Counter()
                for h,n in accum.items():
                    for k,m in polynomial(u).items():
                        tmp[h+k]+=n*m
                accum=tmp
            result.update(accum)
        check(sum(n*367**(h//5) for h,n in result.items())==g.weights[t],
              'direct and polynomial counts disagree')
        return dict(result)
    return polynomial


def analyze(g,instructions):
    base=read(DATA/'templates.json')
    check(g.template_mass==int(base['result']['M']),'verify the starting families')
    counts=compose(g,base['instructions']['rows'],instructions)
    value=polynomials(g)(g.interior_root)
    g.interior_coeff=value
    g.interior_mass=g.weights[g.interior_root]
    result=certify(value)
    a,b=int(result['numerator']),int(result['scale'])
    check(scaled(g.template_coeff,a,b)<a**WIDTH,'previous root')
    check(a**WIDTH>g.direct_mass*b**WIDTH,'direct rate')
    check(max(value)<WIDTH and sum(value.values())<=7**WIDTH,'template support')
    return dict(width=WIDTH,rows=len(g.interior_rows),pairs=comb(len(g.interior_rows),2),
                edits=len(instructions),**counts,base_count=str(g.interior_mass),**result)


def validate(g,doc):
    check(doc.keys()=={'instructions','result'},'refinement fields')
    out=analyze(g,doc['instructions'])
    check(out==doc['result'],'refinement certificate')
    return out


if __name__=='__main__':
    d=read(DATA/'code.json.gz')
    base=verify(*unpack(d),d['M'],d['lower'],d['switches'],d['variants'],d['links'],d['copies'])
    g=ordinary(d,base['side_counts'])
    verify_both(g)
    print(json.dumps(validate(g,read(DATA/'interior.json')),indent=2))
