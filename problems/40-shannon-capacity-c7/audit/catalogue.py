"""Verify the expanded menu and its polynomial clique prices.

This is an upper comparison only for histories on the stated row graph.
It uses exact integer arithmetic, without an optimization library.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify import DATA, Grammar, read, check

LENGTHS=(40,80,55)*2


def menus(g,source,catalogue,selection):
    rows=source['instructions']['rows']
    check(len(rows)==419,'initial pool')
    permitted=[[[t] for t in row] for row in rows]
    labels=list(g.tokens)
    special={}
    def open_piece(w):
        if w not in special:
            special[w]=g.leaf('unassigned',str(w),w,1)
        return special[w]
    def change(x,paths):
        if not paths:return x
        if x in g.leaves:
            k,_=g.leaves[x]
            check(k in ('inside','outside') and paths=={()},'substitution endpoint')
            return open_piece(g.widths[x]) if k=='inside' else None
        slots=defaultdict(set)
        parts=g.rows[x]
        for p in paths:
            i,j,*more=p
            check(0<=i<len(parts) and 0<=j<len(parts[i]),'path range')
            slots[i,j].add(tuple(more))
        kept=[]
        for i,u in enumerate(parts):
            v=tuple(change(t,slots[i,j]) for j,t in enumerate(u))
            if None not in v:kept.append(v)
        if not kept:return None
        return g.union(kept,tuple(g.widths[t] for t in parts[0]))
    for k,ops in catalogue:
        check(0<=k<len(g.tokens) and ops,'bad variant')
        paths=set(map(tuple,ops))
        check(len(paths)==len(ops),'repeated instruction')
        t=change(g.tokens[k],paths)
        check(t is not None and g.widths[t]==g.widths[g.tokens[k]],'variant')
        for i,r in enumerate(rows):
            for j,x in enumerate(r):
                if x==k:permitted[i][j].append(len(labels))
        labels.append(t)
    patterns=sorted({p for choices in permitted for p in product(*choices)})
    check(len(patterns)==9841,'expanded pool')
    def decode(j,t):
        return open_piece(LENGTHS[j]) if t==-1 else labels[t]
    forms=[tuple(decode(j,t) for j,t in enumerate(row)) for row in patterns]
    check(len(forms)==len(set(forms)),'duplicate rows')
    choose=[[decode(j,t) for j,t in enumerate(row)] for row in rows]
    seen=set()
    for j,t,ops,use in selection['instructions']:
        new=change(g.tokens[t],set(map(tuple,ops)))
        for i in use:
            check((i,j) not in seen and rows[i][j]==t,'placement')
            seen.add((i,j))
            choose[i][j]=new
    index={p:i for i,p in enumerate(forms)}
    witness=[index[tuple(row)] for row in choose]
    check(len(witness)==len(set(witness))==419,'attainment')
    @cache
    def polynomial(x):
        if x in g.leaves:
            h=g.widths[x] if g.leaves[x][0]=='unassigned' else 0
            return {h:g.weights[x]}
        return total(g.rows[x])
    def total(rows):
        p=Counter()
        for row in rows:
            q={0:1}
            for x in row:
                product=Counter()
                for d,s in polynomial(x).items():
                    for h,m in q.items():product[d+h]+=s*m
                q=product
            p.update(q)
        return p
    weights=[total([r]) for r in forms]
    # All-touches masks are intersected across the six aligned positions.
    conflicts=[(1<<len(forms))-1 for r in forms]
    for col in zip(*forms,strict=True):
        group=defaultdict(int)
        for i,x in enumerate(col):group[x]|=1<<i
        masks={x:sum(bits for y,bits in group.items() if not g.apart(x,y)) for x in group}
        for i,x in enumerate(col):conflicts[i]&=masks[x]
    chosen=sum(1<<j for j in witness)
    check(all(conflicts[i]&chosen==1<<i for i in witness),'dependent choices')
    check(all(m>>i&1 for i,m in enumerate(conflicts)),'diagonal')
    return conflicts,weights,witness


def solve(eq,bounds,columns):
    """Fraction-free elimination on the active clique incidence matrix.

    Bounds enclose the right sides after multiplying by a common scale.
    The nonzero pivots are an invertibility certificate. Normalize rows
    by integer gcds, always rounding outwards.
    """
    import heapq
    from math import gcd
    check(len(eq)==columns,'non-square basis')
    current={i:({j:1 for j in v},*bounds[i]) for i,v in eq.items()}
    use=[set() for _ in range(columns)]
    priority=[]
    for i,(row,lo,hi) in current.items():
        heapq.heappush(priority,(len(row),i))
        for j in row:use[j].add(i)
    equations=[]
    while current:
        while priority:
            count,i=heapq.heappop(priority)
            if i in current and count==len(current[i][0]):break
        else:raise ValueError('lost pivot row')
        row,lo,hi=current.pop(i)
        check(row,'singular incidence matrix')
        pivot=min(row,key=lambda j:(len(use[j]),abs(row[j]),j))
        for j in row:use[j].remove(i)
        lead=row.pop(pivot)
        if lead<0:
            lead=-lead
            row={k:-v for k,v in row.items()}
            lo,hi=-hi,-lo
        for t in sorted(use[pivot]):
            raw,l,h=current[t]
            x=raw.pop(pivot)
            common=gcd(x,lead)
            mul,v=lead//common,x//common
            # Subtract v times the pivot row after multiplying by mul.
            l=mul*l-v*(hi if v>0 else lo)
            h=mul*h-v*(lo if v>0 else hi)
            if mul!=1:
                raw={j:mul*y for j,y in raw.items()}
            for j,y in row.items():
                z=raw.get(j,0)-v*y
                if z:
                    if j not in raw:use[j].add(t)
                    raw[j]=z
                else:
                    del raw[j]
                    use[j].remove(t)
            check(raw,'singular system')
            m=gcd(*raw.values())
            if m>1:
                raw={j:y//m for j,y in raw.items()}
                l,h=l//m,-(-h//m)
            current[t]=(raw,l,h)
            heapq.heappush(priority,(len(raw),t))
        equations.append((pivot,lead,row,lo,hi))
    values={}
    for j,m,r,l,h in reversed(equations):
        for t,v in r.items():
            a,b=values[t]
            l-=v*(b if v>0 else a)
            h-=v*(a if v>0 else b)
        values[j]=l//m,-(-h//m)
    return values


def compare(basis,conflicts,weights,witness,goal):
    n=len(conflicts)
    tight=basis['tight']
    cliques=basis['cliques']
    chosen=sum(1<<i for i in witness)
    check(len(tight)==len(set(tight))==len(cliques)==2968 and
          set(witness)<=set(tight)<=set(range(n)),'basis')
    expected=Counter({int(k):int(x) for k,x in goal['coefficients'].items()})
    total=Counter()
    for i in witness:total.update(weights[i])
    check(total==expected,'attainment polynomial')
    a=int(goal['lower'].replace('.',''))
    b=10**36
    def residual(u):
        return sum(x*u**h*b**(350-h) for h,x in expected.items())-u**350
    check(residual(a)>0>residual(a+1),'root bracket')
    exponents=set().union(*weights)
    check(min(exponents)>=0 and max(exponents)<350,'star counts')
    s=10**80
    low={k:s*a**k//b**k for k in exponents}
    high={k:-(-s*(a+1)**k//b**k) for k in exponents}
    box=[(sum(z*low[k] for k,z in row.items()),sum(z*high[k] for k,z in row.items()))
         for row in weights]
    eq={i:[] for i in tight}
    outside=defaultdict(list)
    for j,c in enumerate(cliques):
        check(c==sorted(set(c)) and 0<=c[0]<=c[-1]<n,'clique format')
        mask=sum(1<<i for i in c)
        check(all(conflicts[i]&mask==mask for i in c),'non-clique')
        check((chosen&mask).bit_count()==1,'one selected vertex per clique')
        for i in c:
            if i in eq:eq[i].append(j)
            else:outside[i].append(j)
    check(len(eq)+len(outside)==n,'uncovered vertex')
    y=solve(eq,box,len(cliques))
    check(len(y)==len(cliques) and all(l>=0 and h>=l for l,h in y.values()),'negative price')
    for i,inc in outside.items():
        check(sum(y[j][0] for j in inc)>=box[i][1],'underweight '+str(i))
    print('PASS',len(cliques),'cliques',n,'vertices',
          (sum(m.bit_count() for m in conflicts)-n)//2,'edges',
          'largest clique used',max(map(len,cliques)),
          'binding',len(eq),'remaining',len(outside),'degree',max(exponents),flush=True)


if __name__=='__main__':
    doc=read(DATA/'code.json.gz')
    g=Grammar(read(DATA/'verified.json')['side_counts'],doc['switches'],
              doc['variants'],doc['links'],doc['copies'])
    selection=read(DATA/'interior.json')
    graph,weights,witness=menus(g,read(DATA/'templates.json'),read(DATA/'catalogue.json'),selection)
    compare(read(DATA/'prices.json'),graph,weights,witness,selection['result'])
