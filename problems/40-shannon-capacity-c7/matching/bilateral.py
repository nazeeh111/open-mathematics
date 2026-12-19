#!/usr/bin/env python3
"""Prove a matching certificate with requests on either side.

There are at most two marked slots in each block. The left block
may have a mixture of places for its children and requests at its
parent. The right block has only requests. Each supply instruction
selects a pool of the prescribed physical width.
"""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations,product
import json
from math import prod
from pathlib import Path

from slots import (ROOT, check, prepare, inputs, codebooks, EDGE, DEN, prove)
from labels import width
from raw import times
from flow import PROB, G, scale, cross, valuation

TYPES=tuple(product(range(1,19),range(2)))
ZERO=(0,)*(1+len(TYPES))
ONE=(1,)+ZERO[1:]
LINKS=((0,0),(1,2),(2,3),(3,4),(4,1))


def private(aux,frames,items):
    """Tables stored in the requesting copy. Only total weights are used."""
    from raw import plus
    flip=aux['flip']
    rules=aux['binary']
    seed,counts=frames[1]
    atoms={x:plus(parts) for x,parts in counts.items()}
    a=(1,seed,atoms)
    b=(1,{(flip[x],flip[y]) for x,y in seed},{x:atoms[flip[x]] for x in atoms})

    def parse(stream):
        token=next(stream)
        if token=='a':return a
        if token=='b':return b
        check(token=='(','private tree')
        k,E,u=parse(stream)
        l,F,v=parse(stream)
        check(next(stream)==')' and k+l<=15,'private product')
        def apart(r,s):
            return (r[0],s[0]) in E or (r[1],s[1]) in F
        def gap(x,y):
            return all(apart(r,s) for r in rules[x] for s in rules[y])
        left={**u,'*':{0:1}}
        weight={}
        for x,words in rules.items():
            check(all(apart(r,s) for r,s in combinations(words,2)),'private union')
            weight[x]=plus(times(left[i],v[j]) for i,j in words)
        return k+l,{(x,y) for x in rules for y in rules if gap(x,y)},weight

    result=frames.copy()
    for i,item in enumerate(items,19):
        check(type(item) is str and 1<=len(item)<=43,'private string')
        stream=iter(item)
        k,edges,values=parse(stream)
        check(next(stream,None) is None,'unused token')
        # An entry with no role constraint is recorded with a single
        # dummy role. Its parts have already been combined above.
        result[i]=edges,{x:({},p,{},{}) for x,p in values.items()}
    return result


def physical(b,variants):
    if len(b)==1:return b
    return tuple(t if variants and t>=19 else width(t) for t in b)


def decode(plan):
    check(0<len(plan['policies'])<=192,'reservation limit')
    check(type(plan['numerator']) is int and 3*DEN<plan['numerator']<4*DEN,'threshold')
    for name in ('x','u'):
        check(len(plan[name])==len(TYPES) and all(type(a) is int and 0<a<2*DEN
                                                   for a in plan[name]),name)
    specs=[]
    required=set()
    variants=plan.get('private',[])
    check(len(variants)<=512,'number of private tables')
    limit=18+len(variants) if variants else 27
    for policy in plan['policies']:
        check(0<len(policy)<=512 and sum(a[0] for a in policy)==PROB,'probability')
        spec=set()
        used=set()
        for n,j,*b in policy:
            check(all(type(t) is int for t in (n,j,*b)) and n>0,'instruction')
            check((j,*b) not in used,'repeated alternative')
            used.add((j,*b))
            if j==-1:
                check(len(b)==1 and 1<=b[0]<=18,'supplier')
                k=width(b[0])
            else:
                check(0<=j<len(b)<=4,'distinguished entry')
                if len(b)==1:
                    check(-9<=b[0]<=-1 or 1<=b[0]<=9 or 11<=b[0]<=18,'singleton')
                    k=width(abs(b[0]))
                else:
                    check(all(1<=t<=limit for t in b) and b[j]<=9,'pool order')
                    k=b[j]
                required.add(physical(tuple(b),variants))
            spec.add((j==-1,k))
        sole,=spec
        specs.append(sole)
    return specs,required


def closed_tables(doc,plan):
    """Read two deterministic lists. All nondistinguished entries are local."""
    if 'closed' not in plan:return {}
    use=plan['closed']
    check(type(use) is list and len(use)==2,'number of closed lists')
    chosen={}
    for k,(j,*w) in enumerate(use,2):
        check(all(type(i) is int for i in (j,*w)) and 0<=j<len(w)<=4
              and w[j]==k,'closed entry position')
        others=w[:j]+w[j+1:]
        check(others and all(19<=i<19+len(plan['private']) for i in others),
              'closed list may use only private partners')
        counts=[sum(c in 'ab' for c in plan['private'][i-19]) for i in others]
        check(sum(counts)<=40,'closed list is too long')
        chosen[k]=(j,tuple(w))
    return chosen


def substitute(g,chosen,terms):
    """Propagate weights and the possible locations of a closed terminal.

    Locations are measured from the start of a state, in five-letter groups.
    Under a union the same private space can serve different branches.
    Products may never have two branches using this space simultaneously.
    """
    from raw import plus
    vals=[]
    positions=[]
    for i,(op,*args) in enumerate(g.ops):
        where=set()
        if op in ('P','Q'):
            k,=args
            where={(0,k)}
            v=g.value[i]
            if k in chosen:
                j,w=chosen[k]
                seq=[poly for roles,poly in terms[w].items() if roles[j]==int(op=='Q')]
                check(seq,'empty closed role')
                v=plus(seq)
        elif op=='x':
            a,b=args
            v=times(vals[a],vals[b])
            where=positions[a]|{(u+g.width[a],k) for u,k in positions[b]}
        elif op=='+':
            v=plus(vals[z] for z in args)
            where=set().union(*(positions[z] for z in args))
        else:v=g.value[i]
        vals.append(v)
        positions.append(where)
    # Separate check of disjointness only for the expressions actually used.
    from functools import cache
    @cache
    def single(i):
        op,*args=g.ops[i]
        if op=='x':
            a,b=args
            check(not positions[a] or not positions[b],'two simultaneous closed entries')
        if op in ('x','+'):
            for j in args:single(j)
    @cache
    def weight(s,i):
        single(i)
        check(not positions[i] or (s==1 and positions[i]<={(9,2),(9,3)}),
              'a closed entry is outside the reserved position')
        check(max(vals[i])<=g.width[i]+40,'closed state degree')
        return vals[i]
    return weight


def coupled_rows(plan,need):
    """Index the deterministic requests with two distinguished entries."""
    pairs=plan.get('couplings',[])
    ids={}
    start=len(plan['policies'])
    check(start+len(pairs)<=192,'too many policies')
    for h,record in enumerate(pairs,start):
        a,b=record['slots']
        j,k,*w=record['query']
        check(all(type(i)is int for i in (a,b,j,k,*w)), 'paired integer data')
        check(0<=a<3 and 0<=b<3 and a!=b,'paired slots')
        check(0<=j<len(w)<=4 and 0<=k<len(w) and j!=k,
              'paired instructions')
        check(all(1<=v<=18+len(plan['private']) for v in w) and max(w[j],w[k])<=9,
              'paired widths')
        need.add(physical(tuple(w),plan['private']))
        check(len(record['rows'])>0,'empty pairing')
        for i in record['rows']:
            check(type(i)is int and 0<=i<6329 and i not in ids,'paired row')
            ids[i]=(h,a,b,w[j],w[k])
    if ids:
        print('two-entry requests',len(pairs),len(ids),'rows',flush=True)
    return ids


def blocks(doc,g,markers,edits,specs,policy_rows,left,order=None,value=None,paired=None):
    if order is not None:
        check(left and type(order) is list and len(order)==6329,'supply order')
    replace={(j,x):y for j,x,y in edits}
    check(len(replace)==len(edits) and len(policy_rows)==6329,'edit count or list')
    index=[]
    seen=set()
    mask=[0]*5
    location=[defaultdict(int) for _ in range(3)]
    jobs=[defaultdict(int) for _ in range(3)]
    bins=[]
    requests=Counter()
    for i,rows in enumerate(doc['blocks']):
        pool=defaultdict(Counter)
        for _,v,js in rows:
            n=len(index)
            row=tuple(replace.get((s,t),t) for s,t in enumerate(v))
            check(all(type(t) is int and 0<=t<len(markers) for t in row)
                  and [g.width[t] for t in row]==[7,13,10],'block widths')
            mask[i]|=1<<n
            for s,t in enumerate(row):
                location[s][t]|=1<<n
                if t!=v[s]:seen.add((s,v[s]))
            marked=[s for s,t in enumerate(row) if markers[t] is not None]
            check(len(marked)<=2,'marks per block')
            if order is not None:
                js=order[n]
                check(type(js) is list and all(type(s) is int and s in marked for s in js)
                      and len(set(js))==len(js),'ordered subset of marked slots')
            supply={}
            demand=[]
            joint=None
            if paired and n in paired:
                check(not left,'two distinguished entries on the right')
                code,A,B,u,w=paired[n]
                check(A in marked and markers[row[A]][0]==u,'first paired width')
                first=markers[row[A]][1]
                if first==0:
                    check(marked==[A],'expected only the primary mark')
                    v=row[B]
                    while g.ops[v][0]=='x':
                        v=g.ops[v][1]
                    check(tuple(g.ops[v])==('*',w),'no leading free interval')
                    kind=0
                else:
                    check(set(marked)=={A,B} and markers[row[B]][0]==w,'second paired width')
                    kind=1+markers[row[B]][1]
                joint=(code,kind)
            for s,h in zip(marked,policy_rows[n],strict=True):
                check(type(h) is int and 0<=h<len(specs),'policy index')
                k,a=markers[row[s]]
                check(specs[h]==(left and s in js,k),'incorrect form or width')
                if specs[h][0]:supply[s]=(s,h,a)
                else:
                    if joint is not None:h=joint[0]
                    jobs[s][h,a]|=1<<n
                    demand.append((s,h,a))
            offer=tuple(supply[s] for s in js) if left else ()
            check(len(offer)==len(supply),'ordered support')
            requests[len(offer),len(demand)]+=1
            key=(tuple(t[1:] for t in offer),
                 (joint,) if joint is not None else tuple(t[1:] for t in demand))
            nums=[value(s,t) if value else g.value[t] for s,t in enumerate(row)]
            pool[key].update(times(*nums))
            index.append((i,row,offer,demand))
        bins.append({s:dict(w) for s,w in pool.items()})
    check(len(index)==6329 and set(replace)==seen,'replacement addresses')
    link=[sum(m for j,m in enumerate(mask) if i==j or (min(i,j),max(i,j)) in EDGE)
          for i in range(5)]
    gaps=[{x:sum(b for y,b in d.items() if g.gap(x,y)) for x in d} for d in location]
    totals=Counter()
    for n,(i,row,S,D) in enumerate(index):
        pending=link[i]&((1<<n)-1)
        totals['required']+=pending.bit_count()
        for s,t in enumerate(row):pending&=~gaps[s][t]
        for s,h,a in D:
            hit=pending&jobs[s][h,1-a]
            totals['request']+=hit.bit_count()
            pending^=hit
        while pending:
            b=pending&-pending
            pending^=b
            other=index[b.bit_length()-1][2]
            for j,(tag,tag2) in enumerate(zip(S,other)):
                if tag==tag2:continue
                check(tag[:2]==tag2[:2] and tag[2]!=tag2[2],'supply alignment')
                totals['supply'+str(j)]+=1
                break
            else:raise ValueError('unresolved pair at row '+str(n))
    print('left' if left else 'right',list(map(len,bins)),dict(requests),dict(totals),flush=True)
    return bins


def add(terms):
    out=list(ZERO)
    for x in terms:
        for i,y in enumerate(x):out[i]+=y
    return tuple(out)


def sum_orders(plan,joint,wt):
    prices=dict(zip(TYPES,plan['x'],strict=True))
    offers=defaultdict(list)
    requests=defaultdict(list)
    for h,policy in enumerate(plan['policies']):
        for n,j,*b in policy:
            if j==-1:
                for a in range(2):offers[h,a].append(((b[0],a),n*(G//PROB)))
                continue
            # Entries above 18 have dedicated local coordinates. Their
            # weights are already in p and they consume no parent mark.
            for roles,p in joint[physical(tuple(b),plan.get("private"))].items():
                used=tuple((v,a) for d,(v,a) in enumerate(zip(b,roles,strict=True)) if d!=j and v<=18)
                cost=n*wt(p)*prod(prices[r] for r in used)//(PROB*DEN**len(used))
                check(cost>0,'request rounding')
                requests[h,roles[j]].append(scale(cost,(1,)+tuple(used.count(t) for t in TYPES)))
    for h,record in enumerate(plan.get('couplings',[]),len(plan['policies'])):
        j,k,*w=record['query']
        for r,poly in joint[physical(tuple(w),plan['private'])].items():
            tag=1+r[k] if r[j] else 0
            used=tuple((v,a) for d,(v,a) in enumerate(zip(w,r,strict=True))
                       if d not in (j,k) and v<=18)
            cost=wt(poly)*prod(prices[t] for t in used)//DEN**len(used)
            check(cost>0,'paired request rounding')
            requests[h,tag].append(scale(cost,(1,)+tuple(used.count(t) for t in TYPES)))
    check(G%PROB==0,'probability denominator')
    return offers,{t:add(v) for t,v in requests.items()}


def evaluate(left,right,terms,plan):
    wt=valuation(plan['numerator'],70 if 'closed' in plan else 60)
    offers,requests=sum_orders(plan,terms,wt)
    def mass(S,D,p):
        v=scale(wt(p)*G**(2-len(S)-len(D)),ONE)
        for z in D:v=cross(v,requests.get(z,ZERO))
        return v
    R=[add(mass(S,D,p) for (S,D),p in row.items()) for row in right]
    totals=defaultdict(list)
    for i,j in LINKS:
        for (S,D),p in left[i].items():
            v=cross(mass(S,D,p),R[j])
            if not v[0]:continue
            for comb in product(*(offers[tag] for tag in S)):
                sig=tuple(s for s,c in comb)
                totals[sig].append(scale(prod(c for s,c in comb),v))
    return {s:add(parts) for s,parts in totals.items()}

def rebalance(v,plan):
    """A linear correction that uses every signature containing a type."""
    from matching.check import solution
    from math import gcd
    u=dict(zip(TYPES,plan['u'],strict=True))
    initial={s:DEN**(2-len(s))*prod(u[t] for t in s) for s in v}
    system=[]
    for i,t in enumerate(TYPES):
        row=Counter()
        end=0
        for s,w in v.items():
            y=initial[s]*(s.count(t)*w[0]-w[i+1])
            end-=y
            for j in s:row[j]+=y
        system.append([row[j] for j in TYPES]+[end])
    den,numbers=solution(system)
    common=gcd(den,*numbers)
    factors=[d//common for d in (den,*numbers)]
    offsets=dict(zip(TYPES,factors[1:],strict=True))
    c={s:v0*(factors[0]+sum(offsets[t] for t in s)) for s,v0 in initial.items()}
    check(min(c.values())>0,'nonpositive factor')
    return c,factors


def prove_tables(plan,v):
    check(len(v)<=10000 and () in v,'input signatures')
    print('signatures',len(v),'smallest positive weight bits',
          min(x[0].bit_length() for x in v.values()),flush=True)
    c,basis=rebalance(v,plan)
    proof=prove(v,c,plan,TYPES,degree=6,parameters=basis)
    proof['total']=hex(proof['total'])
    for k in ('demand','basis'):proof[k]=list(map(hex,proof[k]))
    print('total SHA-256',sha256(proof['total'].encode()).hexdigest(),flush=True)
    return proof


def joint_frames(doc,plan):
    """Replace only the five-letter inputs to the joint-code tables."""
    from raw import frame_tables
    from verify import physical
    data=plan['atoms']
    aux=doc['auxiliary']
    keys=sorted(aux['atoms'])
    check(sorted(data)==keys,'joint labels')
    codes=[]
    for k in keys:
        w=data[k]
        check(type(w) is list and all(type(t) is int and 0<=t<7**5 for t in w),'joint input')
        physical(tuple(w))
        codes.append(tuple(w))
    return frame_tables(codes,{**aux,'atoms':{k:[i] for i,k in enumerate(keys)}})


def revised_books(doc,frames,sides,need):
    """Change each quartet according to its final entry."""
    from raw import list_books
    result=codebooks(doc,frames,sides,{b for b in need if len(b)!=4})
    before=set(doc['auxiliary']['rowsets']['4'])
    check(len(before)==29 and 'NVAB' in before,'four-entry input')
    common=(before-{'NVAB','VVNV'})|{'ZVAB','HVFV'}
    last_free=sorted((common-{'HADH','VADB'})|{'VAD*'})
    last_mark=sorted((common-{'NVNA','ZVVV'})|{'NVFA','NVHV'})
    check(len(last_free)==28 and len(last_mark)==29,'quartet size')
    tables=frames.copy()
    for k,(edges,labels) in frames.items():
        if k>18:
            tables[k]=edges,{**labels,'*':({},{0:1},{},{})}
    for flag,rows in [(True,last_free),(False,last_mark)]:
        shapes={b for b in need if len(b)==4 and (b[3]>18)==flag}
        result.update(list_books(tables,{4:rows},shapes))
        print('quartet length',len(rows),'distinct shapes',len(shapes),flush=True)
    check(set(result)==need,'coverage of joint codes')
    return result


def inspect(doc,prepared,plan,edits):
    _,_,frames,g,marks,sides=prepared
    specs,need=decode(plan)
    paired=coupled_rows(plan,need)
    check(tuple(map(tuple,doc['scheme']['rows']))==LINKS,'outer indices')
    chosen=closed_tables(doc,plan)
    need.update(w for j,w in chosen.values())
    if 'atoms' in plan:frames=joint_frames(doc,plan)
    if 'refinement' in plan:
        from leafdag import refined
        frames=refined(plan,frames)
    if plan.get('private'):
        frames=private(doc['auxiliary'],frames,plan['private'])
    if 'quartets' in plan:
        check(plan['quartets']==2 and plan.get('private'),'quartet version')
        terms=revised_books(doc,frames,sides,need)
    else:terms=codebooks(doc,frames,sides,need)
    value=substitute(g,chosen,terms) if chosen else None
    left=blocks(doc,g,marks,edits,specs,plan['left'],True,plan.get('order'),value)
    right=blocks(doc,g,marks,edits,specs,plan['tags'],False,value=value,paired=paired)
    print('policies',len(specs),'supply',sum(a for a,k in specs),
          'physical lists',len(terms),'role profiles',sum(map(len,terms.values())),flush=True)
    v=evaluate(left,right,terms,plan)
    return prove_tables(plan,v)


def compare(proof,prior_plan='labels-plan.json'):
    t=proof['threshold']
    earlier=json.loads((ROOT/prior_plan).read_bytes())['numerator']
    check(t>earlier and (t-earlier)*100*3**99>DEN,'prior threshold')
    prior=json.loads((ROOT.parent/'marks'/'comparisons.json').read_bytes())
    prior['liu']=json.loads((ROOT.parent/'data'/'liu.json').read_bytes())
    input_pairs=[(int(r['M']),r['dimension']) for r in prior.values()]+[(367,5),(134753,10)]
    check(len(input_pairs)==21 and all(t**d>M*DEN**d for M,d in input_pairs),'earlier counts')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    source=p.add_mutually_exclusive_group()
    source.add_argument('--plan',type=Path)
    source.add_argument('--tuned',action='store_true',help='check the second certificate')
    source.add_argument('--select',action='store_true',help='choose the order at each row')
    source.add_argument('--inner',action='store_true',help='use internal private partners')
    source.add_argument('--quartets',action='store_true',help='replace four-entry products')
    source.add_argument('--ports',action='store_true',help='use the revised five-letter inputs')
    source.add_argument('--prices',action='store_true',help='use the revised policies and prices')
    p.add_argument('--save',type=Path)
    source.add_argument('--branches',action='store_true',help='use specialized subtrees')
    source.add_argument('--shapes',action='store_true',help='choose a different tree at each width')
    source.add_argument('--products',action='store_true',help='revised product unions and policies')
    source.add_argument('--paired',action='store_true',help='couple two local entries on the right')
    source.add_argument('--rebalance',action='store_true',help='reassign requests with the enlarged groups')
    source.add_argument('--revised',action='store_true',help='change five group lists and enlarge one tree')
    source.add_argument('--offers',action='store_true',help='supply the second mark in twelve more rows')
    args=p.parse_args()
    stem=next((name for name in ('offers','revised','rebalance','paired','products','shapes','branches','prices','ports','quartets','inner','select','tuned')
               if getattr(args,name)),'both')
    path=args.plan or ROOT/(stem+'-plan.json')
    plan=json.loads(path.read_bytes())
    edits=json.loads((ROOT/'slots.json').read_bytes())
    doc=inputs()
    proof=inspect(doc,prepare(doc,True),plan,edits)
    prior=('select-plan.json' if 'closed' in plan else 'tuned-plan.json' if 'order' in plan
           else 'both-plan.json' if args.tuned else 'labels-plan.json')
    if 'quartets' in plan:prior='inner-plan.json'
    if 'atoms' in plan:prior='quartets-plan.json'
    if args.prices:prior='ports-plan.json'
    if 'refinement' in plan:prior='prices-plan.json'
    if plan.get('refinement',{}).get('reshaped'):prior='branches-plan.json'
    if args.products:prior='shapes-plan.json'
    if 'couplings' in plan:prior='products-plan.json'
    if args.rebalance:prior='paired-plan.json'
    if args.revised:prior='rebalance-plan.json'
    if args.offers:prior='revised-plan.json'
    compare(proof,prior)
    if args.save:
        with args.save.open('x') as file:
            json.dump(proof,file,indent=1)
            file.write('\n')
    else:
        check(proof==json.loads((ROOT/(stem+'-totals.json')).read_bytes()),'totals')
    print('PASS two-sided requests',proof['threshold'],flush=True)
