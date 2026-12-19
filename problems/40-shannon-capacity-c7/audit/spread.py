"""Third calculation for the two-sided policies.

Expand the alternatives in each block before multiplying the two
totals. The source arithmetic of expanded.py is reused through the
small tables. The geometric tests are in the other two checkers.
"""
import sys
if not __debug__:raise RuntimeError('assertions required')
import gzip,json,itertools as it,hashlib
from math import prod
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction as Fr

import argparse
opt=argparse.ArgumentParser(description=__doc__)
opt.add_argument('--plan',type=Path,default=Path('matching/both-plan.json'))
opt.add_argument('--claim',type=Path,default=Path('matching/both-totals.json'))
opt.add_argument('listing',nargs='?',type=Path)
args=opt.parse_args()
p=json.loads(args.plan.read_bytes())
cert=json.loads(args.claim.read_bytes())
src=Path('marks/ingredients.json.gz')
a=json.loads(gzip.decompress(src.read_bytes()) if src.exists()
             else Path('marks/ingredients.json').read_bytes())
edits={(j,s):z for j,s,z in json.loads(Path('matching/slots.json').read_bytes())}
cert['total']=int(cert['total'],16)
for k in ('demand','basis'):cert[k]=[int(x,16) for x in cert[k]]
def width(k):return (k-1)%9+1
f=a['factors']
S1,S2,S3,S4,S5,S6,S7=f[:7]
m=7**5

def encode(t):return sum(z%7*(7**i) for i,z in enumerate(t))
def point(x):return tuple((x//(7**i))%7 for i in range(5))
def nhd(points):
    return {encode(y) for x in points for y in it.product(*((r-1,r,r+1) for r in point(x)))}
even=nhd(S2)
odd=nhd(S3+S4)
contact=[(i in even)+2*(i in odd) for i in range(m)]
rot=[encode((a,2-c,e,b,2-d)) for a,b,c,d,e in map(point,range(m))]
alt=[encode((2-b,d,a,2-c,e)) for a,b,c,d,e in map(point,range(m))]
assert len(set(rot))==len(set(alt))==m
stats=[Counter((1,contact[rot[x]]) for x in F) for F in f]
assert all(0<u<4 for s in stats for _,u in s)
star={(0,3):1}
stats.append(star)
def fold(x,y):
    out=Counter()
    for (d1,c1),v in x.items():
        for (d2,c2),w in y.items():
            r=0 if not c1*c2 else 3 if 3 in (c1,c2) else 1+int(c1!=c2)
            out[d1+d2,r]+=v*w
    return out
def roles(s):
    R=[Counter(),Counter()]
    for (d,h),v in s.items():
        R[int(h%2==0)][d]+=v
    return R
def poly(*xs):
    q={0:1}
    for arr in xs:
        nxt=Counter()
        for i,X in q.items():
            for j,Y in arr.items():nxt[i+j]+=X*Y
        q=nxt
    return q
def plus(groups):
    a=Counter()
    for u in groups:a.update(u)
    return a
seeds=dict(zip('BNADOHV',f[:7]))
ten={(alt[x],alt[y]) for i,j in ['BB','HD','VA','DV','AH','ON','NO'] for x in seeds[i] for y in seeds[j]}
for line in Path('data/exchanges.txt').read_text().splitlines():
    if line.strip() and not line.startswith('#'):
        sign,x,y=line.split()
        (ten.remove if sign=='-' else ten.add)((int(x),int(y)))
qten=sum(not(contact[x]&contact[y]) for x,y in ten)
assert (len(ten),qten)==(134753,27512)
sides={1:[{1:len(S2)},{1:len(S3)+len(S4)}],2:[{2:len(ten)-qten},{2:qten}]}
for size,rows in a['side'].items():
    agg=Counter()
    for row in rows:
        c={(0,1):1}
        for x in row:c=fold(c,stats[x])
        agg.update(c)
    sides[int(size)]=roles(agg)
aux=a['auxiliary']
T={1:{x:plus(stats[i] for i in v) for x,v in aux['atoms'].items()}}
if 'atoms' in p:
    assert set(p['atoms'])==set(T[1])
    T[1]={k:Counter((1,contact[rot[x]]) for x in w) for k,w in p['atoms'].items()}
    assert all(set(d)<={(1,1),(1,2),(1,3)} for d in T[1].values())
reflected={x:T[1][u] for x,u in aux['flip'].items()}
def combine(x,y):
    L={**x,'*':star}
    return {s:plus(fold(L[u],y[v]) for u,v in row) for s,row in aux['binary'].items()}
for k in range(2,8):T[k]=combine(T[k-1],reflected)
ba=combine(reflected,T[1])
T[8]=combine(T[6],ba)
T[9]=combine(T[6],combine(ba,T[1]))

if 'refinement' in p:
    # Recompute the full polynomials at each node, classified by both
    # contact mask and number of specified five-letter groups.
    s=p['refinement']
    leaf=dict(T[1])
    for x,S in s['additional'].items():
        assert x not in leaf
        leaf[x]=Counter((1,contact[rot[v]]) for v in S)
    store=[]
    for rule in s['nodes']:
        if type(rule) is str:
            z=leaf[rule]
        else:
            def part(i):
                assert -9<=i<len(store)
                return store[i] if i>=0 else star
            z=plus(fold(part(x),part(y)) for x,y in rule)
        store.append(z)
    assert len(s['roots'])==9
    for k,roots in enumerate(s['roots'],1):
        old=T[k]
        T[k]={x:store[j] for x,j in roots.items()}
        assert set(T[k])==set(old)
        for x,z in T[k].items():
            if not s.get('reshaped'):assert plus(roles(z))==plus(roles(old[x]))
            if k==1:assert z==old[x]

def parse(t):
    # Locate the first balanced substring and recurse on its complement.
    if t in ('a','b'):return 1,T[1] if t=='a' else reflected
    assert t[0]=='(' and t[-1]==')'
    d=0
    for i,c in enumerate(t[1:-1],2):
        d+=int(c=='(')-int(c==')')
        if d==0:break
    k,x=parse(t[1:i])
    l,y=parse(t[i:-1])
    return k+l,combine(x,y)
for j,expr in enumerate(p.get('private',[]),19):
    k,t=parse(expr)
    assert 1<=k<=15
    T[j]=t

def select(k,u):
    if u=='*':
        assert k>18 and p['quartets']==2
        return ({0:1},{})
    if k<19 or not p.get('private'):return roles(T[width(k)][u])
    return (plus(roles(T[k][u])),{})
lists={tuple(r[2:]) for group in p['policies'] for r in group if r[1]>=0}
shared={}
for h,record in enumerate(p.get('couplings',[]),len(p['policies'])):
    s,t=record['slots']
    v,w,*A=record['query']
    assert all(type(j) is int for j in (s,t,v,w,*A))
    assert 0<=v<len(A)<=4 and 0<=w<len(A) and v!=w
    assert s!=t and {s,t}<=set(range(3))
    assert max(A[v],A[w])<=9 and 0<min(A)<=max(A)<=18+len(p['private'])
    lists.add(tuple(A))
    assert record['rows']
    for row in record['rows']:
        assert type(row) is int and 0<=row<6329 and row not in shared
        shared[row]=h,s,t,A[v],A[w]
closed=p.get('closed',[])
if 'closed' in p:
    assert len(closed)==2
    for k,(j,*w) in enumerate(closed,2):
        assert 0<=j<len(w)<=4 and w[j]==k and len(w)>1
        others=w[:j]+w[j+1:]
        assert all(19<=c<=18+len(p['private']) for c in others)
        assert sum((len(p['private'][c-19])+2)//3 for c in others)<=40
        lists.add(tuple(w))
joint={}
for w in lists:
    if len(w)==1:
        k=w[0]
        if k>9:
            h=width(k)
            q=sum(prod(45 if a else 322 for a in z)
                  for z in it.product((0,1),repeat=h) if sum(z)%2)
            joint[w]={(0,):{h:367**h-q},(1,):{h:q}}
        else:
            joint[w]={(0,):{0:1}} if k<0 else {(i,):z for i,z in enumerate(sides[k])}
    else:
        Q=defaultdict(Counter)
        rows=[s.replace('NVAB','ZVAB') for s in aux['rowsets'][str(len(w))]]
        if 'quartets' in p and len(w)==4:
            assert p['quartets']==2
            diff={'VVNV':'HVFV'}
            diff.update({'HADH':'','VADB':'VAD*'} if w[3]>18 else
                        {'NVNA':'NVFA','ZVVV':'NVHV'})
            assert set(diff)<=set(rows)
            rows=[diff.get(x,x) for x in rows if diff.get(x,x)]
        for row in rows:
            sel=[select(k,u) for k,u in zip(w,row,strict=True)]
            for e in it.product(range(2),repeat=len(w)):
                y=poly(*(x[z] for x,z in zip(sel,e,strict=True)))
                if y:Q[e].update(y)
        joint[w]=Q
assert lists==set(joint)
inside=sides.copy()
for k,(j,*w) in enumerate(closed,2):
    inside[k]=[plus(d for e,d in joint[tuple(w)].items() if e[j]==r) for r in (0,1)]
    assert all(inside[k])
side=[]; mark=[]; depth=[]
for op,*params in a['grammar']:
    tag=None
    if op in ('+','x'):
        x,y=params[:2]
        if op=='+':
            assert len({depth[k] for k in params})==1 and not any(mark[k] for k in params)
            r=plus(side[k] for k in params)
            k=depth[x]
        else:
            r=poly(side[x],side[y])
            assert not mark[y]
            tag=mark[x]
            k=depth[x]+depth[y]
    else:
        k,=params
        if op=='seed':
            r={1:len(f[k])}; k=1
        elif op in ('P','Q'):r=inside[k][int(op=='Q')]
        else:
            assert op in ('*','markP','markQ')
            r={0:1}
            if op!='*':tag=(k,int(op=='markQ'))
    mark.append(tag); depth.append(k); side.append(r)

L=[]; R=[]; offset=0
for block in a['blocks']:
    l=defaultdict(Counter)
    r=defaultdict(Counter)
    for _,slots,order in block:
        chosen=[edits.get((j,x),x) for j,x in enumerate(slots)]
        tags={j:mark[x] for j,x in enumerate(chosen) if mark[x] is not None}
        if 'order' in p:
            assert len(p['order'])==6329
            order=p['order'][offset]
            assert len(order)==len(set(order)) and all(type(i) is int for i in order)
        assert len(tags)<=2 and set(order)<=set(tags)
        assert [depth[x] for x in chosen]==[7,13,10]
        for ids,store,offers in [(p['left'][offset],l,order),(p['tags'][offset],r,[])]:
            labels={j:(g,tags[j][1]) for j,g in zip(tags,ids,strict=True)}
            sig=tuple(labels[j] for j in offers)
            demand=tuple(labels[j] for j in tags if j not in offers)
            if store is r and offset in shared:
                h,v,w,k,b=shared[offset]
                assert not sig and tags[v][0]==k
                if w in tags:
                    assert set(tags)=={v,w} and tags[v][1] and tags[w][0]==b
                    case=1+tags[w][1]
                else:
                    assert tags=={v:(k,0)}
                    head=a['grammar'][chosen[w]]
                    while head[0]=='x':head=a['grammar'][head[1]]
                    assert head==['*',b]
                    case=0
                demand=((h,case),)
            store[sig,demand].update(poly(*(side[x] for x in chosen)))
        offset+=1
    L.append(l); R.append(r)
print('independent tables',list(map(len,L)),list(map(len,R)),len(joint),sum(map(len,joint.values())),flush=True)
G=10**45;D=10**30;P=10**42
a0=p['numerator']
assert a0==cert['threshold']>3258850451860000000000000000000
a5=a0**5; d5=D**5
h=[10**350]
for _ in range(70 if closed else 60):h.append(h[-1]*d5//a5)
def mass(z):
    v=sum(n*h[k] for k,n in z.items())//10**305
    s=max(z)
    direct=G*sum(n*d5**k*a5**(s-k) for k,n in z.items())//a5**s
    assert direct==v and v>0
    return v
tags=list(it.product(range(1,19),range(2)))
x=dict(zip(tags,p['x'],strict=True))
u=dict(zip(tags,p['u'],strict=True))
order=defaultdict(list)
places=defaultdict(list)
for g,rows in enumerate(p['policies']):
    assert P==sum(r[0] for r in rows) and len(rows)==len({tuple(r[1:]) for r in rows})
    for prob,j,*w in rows:
        if j==-1:
            k,=w
            for role in (0,1):places[g,role].append((prob*G//P,(k,role)))
            continue
        assert 0<=j<len(w)<=4 and prob>0
        for e,z in joint[tuple(w)].items():
            entries=tuple((k,r) for i,(k,r) in enumerate(zip(w,e,strict=True)) if i!=j and k<=18)
            d=mass(z)*prob*prod(x[y] for y in entries)//(P*D**len(entries))
            assert d>0
            order[g,e[j]].append((d,entries,(tuple(w),j,e)))
for g,rec in enumerate(p.get('couplings',[]),len(p['policies'])):
    j,k,*w=rec['query']
    for roles,z in joint[tuple(w)].items():
        key=(g,1+roles[k] if roles[j] else 0)
        entries=tuple((w[i],u) for i,u in enumerate(roles) if i not in (j,k) and w[i]<=18)
        num=mass(z)*prod(x[y] for y in entries)//D**len(entries)
        assert num>0
        order[key].append((num,entries,(tuple(w),j,k,roles)))
for group in order.values():assert len({t for d,e,t in group})==len(group)

V=Counter()
needs=defaultdict(Counter)
J=parts=multi=0
def expand(block):
    coarse=Counter()
    count=Counter()
    repeat=Counter()
    weights=Counter()
    ordered=defaultdict(Counter)
    for (S,D),w in block.items():
        W=mass(w)*G**(2-len(S)-len(D))
        if not all(order[y] for y in D):continue
        for selected in it.product(*(places[y] for y in S)):
            sig=tuple(o for u,o in selected)
            coarse[sig]+=1
            A=W*prod(u for u,o in selected)
            for terms in it.product(*(order[y] for y in D)):
                N=A*prod(w for w,r,z in terms)
                assert N>0
                ws=tuple(t for w,r,z in terms for t in r)
                count[sig]+=1
                repeat[sig]+=int(len(set(ws))<len(ws))
                weights[sig]+=N
                for t in ws:ordered[sig][t]+=N
    return weights,ordered,sum(count.values()),sum(coarse.values()),sum(repeat.values())
for i,j in a['scheme']['rows']:
    b,c,j1,n1,r1=expand(L[i])
    d,e,j2,n2,r2=expand(R[j])
    assert set(d)=={()}
    J+=j1*j2
    parts+=n1*n2
    multi+=j1*j2-(j1-r1)*(j2-r2)
    for sig,value in b.items():
        V[sig]+=value*d[()]
        for t in tags:
            needs[sig][t]+=value*e[()][t]+c[sig][t]*d[()]
print('positive coarse choices',parts,'expanded count J',J,'repeated in one or both blocks',multi,flush=True)
assert 0<len(V)<=10**4 and () in V
basis=cert['basis']
offset=dict(zip(tags,basis[1:],strict=True))
C={s:(basis[0]+sum(offset[t] for t in s))*D**(2-len(s))*prod(u[t] for t in s) for s in V}
assert set(C)==set(V) and min(C.values())>0
Z=sum(C[s]*V[s] for s in V)
assert Z==cert['total']
B=Counter(); requests=Counter(); perwidth=Counter()
for sig in V:
    for z in sig:
        B[z]+=C[sig]*V[sig]
        perwidth[z[0]]+=C[sig]*V[sig]
    for z,n in needs[sig].items():requests[z]+=C[sig]*n
assert min(B[t] for t in tags)>0 and B==requests
assert [B[t] for t in tags]==cert['demand']
assert 0<sum(B.values())<2*Z
gains={}
for sig in sorted(V):
    q=Fr(Z, G**6*C[sig])
    for t in sig:q*=Fr(D*B[t],perwidth[t[0]]*x[t])
    gains[sig]=(q-1)*10**35//1
assert list(gains.values())==cert['gains']
assert min(gains.values())>10**23
print('Z digest',hashlib.sha256(hex(Z).encode()).hexdigest(),'gain floor',min(gains.values()),'where',[s for s,n in gains.items() if n==min(gains.values())],flush=True)
# Rational upper estimates use log 19 < 3 and log 4 < 7/5.
lg10=3; lgt=Fr(7,5)
L0=R0=10**40; h0=10**24; N0=10**500*Z
copy=2100 if closed else 1650
logcost=Fr(lg10,L0)+copy*(Fr(2,L0)+Fr(147456,R0))*lgt+Fr(147456,R0)*(1+41*lg10)
assert logcost<Fr(1,10**31)
pstar=J+len(V)+1
fee=Fr(2*pstar*L0*(2*N0.bit_length()+200*h0),N0)
assert fee<1 and pstar<10**30
lower=(h0-1)*(Fr(1,10**13)-logcost)-4*lg10-4*copy*lgt-1
assert lower>10**10
nlimit=copy*(3+2*h0)
assert nlimit<10**28 and 10**40*lower>nlimit*lgt
records=json.loads(Path('marks/comparisons.json').read_bytes())
records['liu']=json.loads(Path('data/liu.json').read_bytes())
assert len(records)==19 and all(r['dimension']==700 for r in records.values())
for n,j in [(int(r['M']),r['dimension']) for r in records.values()]+[(367,5),(134753,10)]:
    assert a0**j>n*D**j
if closed:
    assert a0**100>(3258851396575*10**18)**100+D**100
if 'order' in p:
    assert a0**100>(3258851323302*10**18)**100+D**100
if 'quartets' in p:assert a0**100>(3258851873685*10**18)**100+D**100
if 'couplings' in p:assert a0**100>(3258852020451*10**18)**100+D**100
if 'refinement' in p:assert a0**100>(3258852000221*10**18)**100+D**100
if p.get('refinement',{}).get('reshaped'):assert a0**100>(3258852007389*10**18)**100+D**100
for pre in [3258850451860000000000000000000,3258850409347000000000000000000,3258850315248000000000000000000,
            3258850165564000000000000000000,3258849407268533348890148094957]:
    assert a0>pre>3*D and 100*3**99*(a0-pre)>D and a0**100>pre**100+D**100
print('P*',pstar,'D(L,R) upper',float(logcost),'logW/S lower',float(lower),'n/S upper',nlimit)
print('PASS expansion by block, 36 equalities, finite endpoints, 21 direct inequalities')


# Optional table for kernel checking the final integer calculation.
if args.listing:
    rows=[[[tags.index(t) for t in sig],V[sig],[needs[sig][t] for t in tags]]
          for sig in sorted(V)]
    with args.listing.open('x') as file:
        json.dump(rows,file,separators=(',',':'))
        file.write('\n')
