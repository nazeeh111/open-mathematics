"""Verify all positive spacings in the residual six-tap cases at 29."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import six_tap_boundaries as boundary


def gap_orders(width):
    for order in product(range(width),repeat=width):
        if set(order)==set(range(max(order)+1)):
            yield order


def ordered_chart(shape,order):
    degree,support=boundary.structure(shape)
    def transform(v):
        return tuple(sum(x for x,j in zip(v,order) if j>=i) for i in range(max(order)+1))
    return transform(degree),tuple(transform(e) for e in support)


def split(chart,i,j,side):
    degree,support=chart
    if not 0<=i<j<len(degree):
        raise ValueError('bad split indices')
    def convert(v):
        u=list(v)
        if side=='=':
            u[i]+=u[j]
            del u[j]
        elif side=='<':
            u[i]+=u[j]
        else:
            u[j]+=u[i]
        return tuple(u)
    return convert(degree),tuple(convert(e) for e in support)


@lru_cache(650)
def box_rows(chart):
    degree,support=chart
    offsets=sorted(set(support)|{boundary.sub(degree,e) for e in support})
    sites=set()
    for a,b in zip(offsets,offsets[1:]):
        if any(x>y for x,y in zip(a,b)):
            raise ValueError('delays out of order')
        sites.update(product(*(range(x,y+1) for x,y in zip(a,b))))
    labels={}
    rows=[]
    for point in sorted(sites):
        row=[]
        for j,e in enumerate(support):
            for ab,offset in enumerate((boundary.sub(degree,e),e)):
                site=boundary.sub(point,offset)
                if min(site)<0<max(site):
                    raise ValueError('undecided delay')
                if min(site)>=0:
                    var=labels.setdefault((site,ab),len(labels)+1) if any(site) else 0
                    row.append((var,2*j+ab))
        rows.append(row)
    return rows


@lru_cache(None)
def parity_relations(w,pattern):
    fixed=sum(w[b//2]*(-12 if b%2 else 1) for b,free in pattern if not free)
    coeff=[w[b//2]*(-12 if b%2 else 1) for b,free in pattern if free]
    allowed=[x for x in range(1<<len(coeff)) if
             (fixed+sum(coeff)-2*sum(c for j,c in enumerate(coeff) if x>>j&1))%29==0]
    if not allowed:
        return ((1,()),)
    origin=allowed[0]
    pivots={}
    for x in allowed[1:]:
        v=x^origin
        while v and v.bit_length()-1 in pivots:
            v^=pivots[v.bit_length()-1]
        if v:
            pivots[v.bit_length()-1]=v
    equations=[]
    for j in range(len(coeff)):
        if j in pivots:
            continue
        h=1<<j
        for pivot,v in sorted(pivots.items()):
            if (h&v).bit_count()%2:h|=1<<pivot
        rhs=(h&origin).bit_count()%2
        # Each emitted relation is checked directly on every actual local sign tuple.
        assert all((h&x).bit_count()%2==rhs for x in allowed)
        equations.append((rhs,tuple(k for k in range(len(coeff)) if h>>k&1)))
    return equations


def incompatible(w,chart):
    basis={}
    for row in box_rows(chart):
        ids=[i for i,_ in row if i]
        for rhs,cols in parity_relations(w,tuple((b,i!=0) for i,b in row)):
            v=rhs
            for c in cols:v^=1<<ids[c]
            while v>1 and v.bit_length() in basis:v^=basis[v.bit_length()]
            if v==1:return True
            if v:basis[v.bit_length()]=v
    return False


@lru_cache(4096)
def characters(chart):
    degree,support=chart
    out=set()
    for bits in product((0,1),repeat=len(degree)):
        def parity(v):
            return sum(a*b for a,b in zip(v,bits))%2
        if not parity(degree):
            out.add(tuple((-1)**parity(v) for v in support))
    return tuple(sorted(out))


def orbit(w,chart):
    return {tuple(a*b%29 for a,b in zip(w,ch)) for ch in characters(chart)}


def representative(w,chart):
    return min(orbit(w,chart))


def branch_words(w,parent,child):
    return sorted({representative(v,child) for v in orbit(w,parent)})


def confirm(shape,w,chart,record,solver,counts):
    if record is None:
        if not incompatible(w,chart):
            raise ValueError('missing chart proof')
        counts['affine leaves']+=1
    elif 'sites' in record:
        boundary.core(shape,w,[tuple(q) for q in record['sites']],solver,chart)
        counts['LRAT leaves']+=1
    else:
        i,j=record['split']
        children=record['children']
        if len(children)!=3:
            raise ValueError('incomplete partition')
        counts['splits']+=1
        for side,entries in zip(('<','=','>'),children):
            child=split(chart,i,j,side)
            extra={tuple(v):r for v,r in entries}
            if len(extra)!=len(entries):
                raise ValueError('repeated child')
            # Restore every parent phase before normalizing on a lower-rank
            # equality face. A character need not descend after two gaps merge.
            for v in branch_words(w,chart,child):
                confirm(shape,v,child,extra.pop(v,None),solver,counts)
            if extra:
                raise ValueError('unexpected coefficient on a child')


def replay(first,second):
    remaining=boundary.replay(first)
    special={}
    for s,word,order,proof in json.loads(second.read_text()):
        key=s,tuple(word),tuple(order)
        if key in special:raise ValueError('duplicate top-level chart')
        special[key]=proof
    solver=boundary.cadical()
    counts={'affine leaves':0,'splits':0,'LRAT leaves':0,'top-level cases':0}
    allowed=set(boundary.scan(29,6)['surviving_coefficients'])
    for s in sorted({name for name,w in remaining}):
        d,sl=boundary.structure(s)
        base=(d,tuple(sl))
        raw={v for v in boundary.raw_candidates(s,allowed) if (s,representative(v,base)) in remaining}
        for order in gap_orders(len(d)):
            chart=ordered_chart(s,order)
            for w in sorted({representative(v,chart) for v in raw}):
                counts['top-level cases']+=1
                confirm(s,w,chart,special.pop((s,w,order),None),solver,counts)
    if special:raise ValueError('extra chart records')
    print('all gap orders excluded:',counts)


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('base',type=Path)
    cli.add_argument('charts',type=Path)
    args=cli.parse_args()
    replay(args.base,args.charts)
