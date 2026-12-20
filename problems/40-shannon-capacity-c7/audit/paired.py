#!/usr/bin/env python3
"""Independent reconstruction of the two grouped certificates.

Adapted from a separate Codex review. The output of the balance
checks includes three changes that would invalidate the arithmetic.
"""
import gzip
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, product
import json
from math import prod
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
if not __debug__:
    raise RuntimeError("assertions required")


def load(rel):
    path = ROOT / (rel + ".json")
    if rel == "marks/ingredients" and not path.exists():
        return json.loads(gzip.decompress(path.with_suffix(".json.gz").read_bytes()))
    return json.loads(path.read_bytes())


ingredients = load('marks/ingredients')
schemes = tuple(map(tuple, ingredients['scheme']['rows']))
assert schemes == ((0,0),(1,2),(2,3),(3,4),(4,1))
edges = {(0,1),(0,3),(1,4),(2,3),(2,4)}
assert all(tuple(sorted((a,c))) in edges or tuple(sorted((b,d))) in edges for (a,b),(c,d) in combinations(schemes,2))
plans = {p:load('matching/'+p+'-plan') for p in ('products','paired','rebalance')}
base = plans['products']
for key,values in plans.items():
    assert all(base[k] == values[k] for k in ('private','order','closed','quartets','atoms','refinement'))
assert all(base[k] == plans['paired'][k] for k in ('policies','left','tags'))
assert all(c in plans['rebalance']['couplings'] for c in plans['paired']['couplings'])
assert base['quartets'] == 2

# A fresh run of this module can test another set of nonprivate
# products. All atom tests and root comparisons below use this input.
if "PRODUCT_INPUT" in globals():
    base = dict(base, refinement=globals()["PRODUCT_INPUT"])
G=10**45
D=10**30
PD=10**42
P,Q,PRIVATE = 0,1,2

# Sparse degree polynomials, each variable counts one group of five specified letters.
def add(*ps):
    out=defaultdict(int)
    for p in ps:
        for d,n in p.items():
            out[d]+=n
    return {d:n for d,n in out.items() if n}


def sub(p,q):
    out=add(p,{d:-n for d,n in q.items()})
    assert all(n>0 for n in out.values())
    return out


def mul(*ps):
    out={0:1}
    for p in ps:
        new=defaultdict(int)
        for d,n in out.items():
            for e,m in p.items():
                if n and m:
                    new[d+e]+=n*m
        out=dict(new)
    return out


# Confusability of five-letter groups via intersections of the five digit constraints.
space=7**5
powers=[7**j for j in range(5)]
digits=[tuple((x//p)%7 for p in powers) for x in range(space)]
bycoord=[[0]*7 for j in range(5)]
for x,row in enumerate(digits):
    for j,v in enumerate(row):
        bycoord[j][v]|=1<<x
near_digit=[[m[(v-1)%7]|m[v]|m[(v+1)%7] for v in range(7)] for m in bycoord]


@cache
def near(x):
    assert 0 <= x < space
    out=(1<<space)-1
    for m,c in zip(near_digit,digits[x]):
        out &= m[c]
    assert out.bit_count()==243 and (out >> x)&1
    return out


def encode(*xs):
    return sum((v%7)*pow7 for v,pow7 in zip(xs,powers,strict=True))


def map2(x):
    a,b,c,d,e=digits[x]
    return encode(2-b,d,a,2-c,e)


def map3(x):
    a,b,c,d,e=digits[x]
    return encode(a,2-c,e,b,2-d)


def isolated(words):
    seen=0
    covered=0
    for x in words:
        assert not (seen&near(x)),('collision in physical set',x)
        seen|=1<<x
        covered|=near(x)
    return seen,covered


def bits(v):
    while v:
        lo=v&(-v)
        yield lo.bit_length()-1
        v-=lo


seed=ingredients['factors'][:7]
B,N,A,Dd,O,H,V=seed
assert list(map(len,seed))==[359,322,19,26,8,8,8]
seed_geom=list(map(isolated,seed))
isolated(N+A+Dd)
nmask=seed_geom[1][0]
admask=seed_geom[2][0] | seed_geom[3][0]
assert all(not(near(x)&(seed_geom[5][0]|seed_geom[6][0])) for x in N)
assert all((near(x)&seed_geom[6][0]) and not (near(x)&seed_geom[5][0]) for x in A)
assert all((near(x)&seed_geom[5][0]) and not (near(x)&seed_geom[6][0]) for x in Dd)


@cache
def mask(x):
    # Even contact 1. Odd contact 2.
    return int(bool(near(x)&nmask)) + 2*int(bool(near(x)&admask))


def contact_product(a,b):
    if a==0 or b==0:
        return 0
    if a==3 or b==3:
        return 3
    return 1 if a==b else 2


def side_codes():
    side={1:({1:len(N)},{1:len(A)+len(Dd)})}
    # Verify all post-exchange pairs for width two by testing second-coordinate masks
    # against every occupied confusable first coordinate.
    level2=set()
    for X,Y in ((B,B),(H,Dd),(V,A),(Dd,V),(A,H),(O,N),(N,O)):
        for x,y in product(X,Y):
            t=(map2(x),map2(y))
            assert t not in level2
            level2.add(t)
    edits=Counter()
    for line in (ROOT / 'data/exchanges.txt').read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        op,u,v=line.split()
        pair=(int(u),int(v))
        if op=='-':
            level2.remove(pair)
        else:
            assert op=='+' and pair not in level2
            level2.add(pair)
        edits[op]+=1
    assert edits=={'+':272,'-':272}
    bins=defaultdict(int)
    roles=Counter()
    for x,y in level2:
        bins[x] |= 1<<y
        roles[0 if mask(x)&mask(y) else 1]+=1
    seen_x=0
    for x,ys in bins.items():
        other_ys=0
        for other in bits(near(x)&seen_x):
            other_ys |= bins[other]
        for y in bits(ys):
            assert not (near(y)&(other_ys|(ys^(1<<y))))
        seen_x |= 1<<x
    assert roles[Q]==27512 and len(level2)==134753
    side[2]=({2:roles[P]},{2:roles[Q]})
    facts=[tuple(map(map3,r)) for r in ingredients['factors']]
    assert len(facts)==217
    geom=[isolated(x) for x in facts]
    classes=[Counter(map(mask,x)) for x in facts]+[{3:1}]
    separated=[tuple(j for j,(v,_) in enumerate(geom) if not(v&coverage)) for _,coverage in geom]+[()]
    count=0
    for k in range(3,10):
        rows=ingredients['side'][str(k)]
        Ppart,Qpart=Counter(),Counter()
        # Bit i designates row i. Group by factor before combining separated sets.
        where=[[0]*218 for pos in range(k)]
        for i,row in enumerate(rows):
            for pos,f in enumerate(row):
                where[pos][f]|=1<<i
        cert=[[sum(where[pos][j] for j in sep) for sep in separated] for pos in range(k)]
        for i,row in enumerate(rows):
            assert len(row)==k and all(0<=f<=217 for f in row)
            proved=0
            degree=k-row.count(217)
            parity={1:1}
            for pos,f in enumerate(row):
                proved |= cert[pos][f]
                updated=Counter()
                for a,u in parity.items():
                    for b,v in classes[f].items():
                        updated[contact_product(a,b)] += u*v
                parity=updated
            assert proved&((1<<i)-1)==(1<<i)-1
            count+=i
            for a,u in parity.items():
                (Ppart if a&1 else Qpart)[degree]+=u
        side[k]=(dict(Ppart),dict(Qpart))
    assert count==63369790
    print('side code checks',len(level2),'ten-letter words,',count,'product-row comparisons',flush=True)
    return side


side=side_codes()
aux=ingredients['auxiliary']
labels=set('ABDFHNVWXYZ')
assert set(base['atoms'])==set(aux['binary'])==labels
assert not set(base['atoms']).intersection(base['refinement']['additional'])
physical={**base['atoms'],**base['refinement']['additional']}
pairs='AD AF AH AN AW AX AZ BH BV DF DN DV DW DY DZ HN HY HZ NV VW VX FH HW'.split()


class Node:
    """Physical set, single free entry, or union of separated products."""
    def __init__(self,key=None,width=None,products=None):
        self.key=key
        self.products=products
        if key is not None:
            self.points=tuple(map(map3,physical[key]))
            self.points_bits,self.cover=isolated(self.points)
            counts=Counter(map(mask,self.points))
            assert counts[0]==0
            self.width=1
            self.all={1:len(self.points)}
            self.even={1:counts[1]} if counts[1] else {}
            self.odd={1:counts[2]} if counts[2] else {}
        elif products is None:
            assert 1<=width<=15
            self.width=width
            self.all,self.even,self.odd={0:1},{},{}
        else:
            assert products
            shape={(x.width,y.width) for x,y in products}
            assert len(shape)==1
            self.width=sum(next(iter(shape)))
            assert all(sep(x,u) or sep(y,v) for (x,y),(u,v) in combinations(products,2))
            self.all=add(*(mul(x.all,y.all) for x,y in products))
            self.even=add(*(add(mul(x.even,y.even),mul(x.odd,y.odd)) for x,y in products))
            self.odd=add(*(add(mul(x.even,y.odd),mul(x.odd,y.even)) for x,y in products))
        self.classes=(sub(self.all,self.odd),self.odd)


@cache
def sep(x,y):
    assert x.width==y.width
    if x is y:
        return False
    if x.key is not None and y.key is not None:
        return not(x.points_bits&y.cover)
    if not(x.products and y.products) or x.products[0][0].width!=y.products[0][0].width:
        return False
    return all(sep(a,c) or sep(b,d) for (a,b),(c,d) in product(x.products,y.products))


@cache
def free(k):
    return Node(width=k)


atoms={key:Node(key=key) for key in physical}
a={k:atoms[k] for k in labels}
b={k:atoms[v] for k,v in aux['flip'].items()}
assert all(sep(a[x],a[y]) for x,y in pairs)
nodes=[]
for raw in base['refinement']['nodes']:
    if isinstance(raw,str):
        node=atoms[raw]
    else:
        assert all(-9<=j<len(nodes) for row in raw for j in row)
        node=Node(products=[tuple(nodes[j] if j>=0 else free(-j) for j in row) for row in raw])
    nodes.append(node)
roots={}
for k,root in enumerate(base['refinement']['roots'],start=1):
    roots[k]={x:nodes[j] for x,j in root.items()}
    assert set(root)==labels and all(n.width==k for n in roots[k].values())
    assert all(sep(roots[k][x],roots[k][y]) for x,y in pairs)
assert len(roots)==9


def private_tree(expr, leaves=(a,b)):
    a,b=leaves
    it=iter(expr)
    def read():
        tok=next(it)
        if tok in ('a','b'):
            return (a if tok=='a' else b),1
        assert tok=='('
        left,m=read()
        right,n=read()
        assert next(it)==')'
        vals={key:Node(products=[(left[x] if x!='*' else free(m),right[y]) for x,y in words])
              for key,words in aux['binary'].items()}
        return vals,m+n
    vals,k=read()
    assert next(it,None) is None and 1<=k<=15
    assert all(n.width==k for n in vals.values())
    return vals


privates={19+i:private_tree(s) for i,s in enumerate(base['private'])}
print('joint code inputs',len(nodes),'nodes,',len(pairs)*len(roots),'required label comparisons,',len(privates),'private expressions',flush=True)


def width(key):
    if key<0:
        assert -9<=key<=-1
        return -key
    if key>=19:
        return privates[key]['A'].width
    assert 1<=key<=18
    return (key-1)%9+1


@cache
def products_for(n,lastprivate):
    prods=aux['rowsets'][str(n)].copy()
    if n==4:
        prods[prods.index('NVAB')]='ZVAB'
        prods[prods.index('VVNV')]='HVFV'
        if lastprivate:
            prods.remove('HADH')
            prods[prods.index('VADB')]='VAD*'
        else:
            prods[prods.index('NVNA')]='NVFA'
            prods[prods.index('ZVVV')]='NVHV'
        assert len(prods)==(28 if lastprivate else 29)
    return prods


def joint_products(keys):
    tabs=[privates[k] if k>18 else roots[width(k)] for k in keys]
    if len(keys)==4:
        assert sep(tabs[2]['F'],tabs[2]['H'])
    for row in products_for(len(keys),keys[-1]>18):
        yield row, tuple(tab[x] if x!='*' else free(width(k)) for x,tab,k in zip(row,tabs,keys,strict=True))


@cache
def joint(keys):
    assert 1<=len(keys)<=4
    if len(keys)==1:
        raw=keys[0]
        k=width(raw)
        if raw<0:
            return {(P,):{0:1}}
        if raw<=9:
            pp,qq=side[k]
        else:
            assert 11<=raw<=18
            pp,qq=({k:(367**k+277**k)//2},{k:(367**k-277**k)//2})
        return {(P,):pp,(Q,):qq}
    assert all(k>0 for k in keys)
    rows=list(joint_products(keys))
    for (_,x),(_,y) in combinations(rows,2):
        assert any(sep(u,v) for u,v in zip(x,y)),(keys,x,y)
    enc=defaultdict(dict)
    for _,ns in rows:
        choices=[[(PRIVATE,n.all)] if k>18 else [(r,p) for r,p in enumerate(n.classes) if p] for k,n in zip(keys,ns)]
        for parts in product(*choices):
            roles,polys=zip(*parts)
            enc[roles]=add(enc[roles],mul(*polys))
    assert all(p and max(p)<=60 for p in enc.values())
    return dict(enc)


internal={}
for k,(j,*keys) in enumerate(base['closed'],start=2):
    assert keys[j]==k and all(x>18 for i,x in enumerate(keys) if i!=j)
    assert sum(width(x) for i,x in enumerate(keys) if i!=j)<=40
    polys=joint(tuple(keys))
    for role in (P,Q):
        internal[k,role]=add(*(p for roles,p in polys.items() if roles[j]==role))
        assert internal[k,role]
# Reconstruct grammar, independent of any instruction or role tests in the bundle.
gram=ingredients['grammar']
assert len(gram)==1444
widths={}
pure={}
marks={}
extras={}
poly={}
for idx,(op,*args) in enumerate(gram):
    marks[idx]=()
    extras[idx]=set()
    pure[idx]=None
    if op in ('+','x'):
        assert all(0<=i<idx for i in args)
        if op=='x':
            i,j=args
            widths[idx]=widths[i]+widths[j]
            marks[idx]=marks[i]+tuple((pos+widths[i],k,a) for pos,k,a in marks[j])
            extras[idx]=extras[i]|{(pos+widths[i],k) for pos,k in extras[j]}
            poly[idx]=mul(poly[i],poly[j])
            if pure[i] is not None and pure[j] is not None:
                pure[idx]=pure[i]^pure[j]
        else:
            widths[idx],={widths[x] for x in args}
            assert all(not marks[x] for x in args)
            extras[idx]=set().union(*(extras[x] for x in args))
            poly[idx]=add(*(poly[x] for x in args))
            p={pure[x] for x in args}
            if len(p)==1:
                pure[idx]=p.pop()
    else:
        k,=args
        if op=='seed':
            assert 0<=k<7
            widths[idx]=1
            pure[idx]={1:0,2:1,3:1}.get(k)
            poly[idx]={1:len(seed[k])}
        else:
            widths[idx]=k
            if op=='*':
                poly[idx]={0:1}
            elif op in ('markP','markQ'):
                marks[idx]=((0,k,int(op=='markQ')),)
                poly[idx]={0:1}
            else:
                assert op in ('P','Q')
                role=int(op=='Q')
                if k in (2,3):
                    poly[idx]=internal[k,role]
                    extras[idx]={(0,k)}
                else:
                    poly[idx]=side[k][role]


@cache
def fixed(i,j):
    assert widths[i]==widths[j]
    if i==j:
        return False
    x,*xs=gram[i]
    y,*ys=gram[j]
    if x==y=='seed':
        return not (seed_geom[xs[0]][0]&seed_geom[ys[0]][1])
    if pure[i]!=None and pure[j]!=None and pure[i]!=pure[j]:
        return True
    if {x,y}=={'Q','P'}:
        return True
    if (x in ('markQ','Q') and pure[j]==0) or (y in ('markQ','Q') and pure[i]==0):
        return True
    if x=='+':
        return all(fixed(s,j) for s in xs)
    if y=='+':
        return all(fixed(i,s) for s in ys)
    if x==y=='x' and widths[xs[0]]==widths[ys[0]]:
        return fixed(xs[0],ys[0]) or fixed(xs[1],ys[1])
    return False


unions=0
for op,*args in gram:
    if op=='+':
        for i,j in combinations(args,2):
            assert fixed(i,j)
            unions+=1
assert unions==695


@cache
def extras_ok(i):
    op,*args=gram[i]
    if op in ('x','+'):
        assert op!='x' or not(extras[args[0]] and extras[args[1]])
        return all(extras_ok(j) for j in args)
    return True


edits={(s,x):y for s,x,y in load('matching/slots')}
assert len(edits)==46
rows=[]
changed=0
extra_rows=0
block_bits=[0]*5
state_bits=[defaultdict(int) for s in range(3)]
for blk,block in enumerate(ingredients['blocks']):
    for _,triple,_ in block:
        r=len(rows)
        expr=tuple(edits.get((s,i),i) for s,i in enumerate(triple))
        changed+=sum(i!=j for i,j in zip(expr,triple))
        assert tuple(widths[i] for i in expr)==(7,13,10)
        assert all(extras_ok(i) for i in expr)
        assert not extras[expr[0]] and not extras[expr[2]]
        assert extras[expr[1]]<={(9,2),(9,3)}
        extra_rows+=bool(extras[expr[1]])
        m={}
        for s,i in enumerate(expr):
            state_bits[s][i]|=1<<r
            if marks[i]:
                (pos,k,a),=marks[i]
                assert pos==0
                m[s]=(k,a)
        assert len(m)<=2
        block_bits[blk]|=1<<r
        remaining=mul(*(poly[i] for i in expr))
        assert max(remaining)<=70
        rows.append((blk,expr,m,remaining))
assert (len(rows),changed,extra_rows)==(6329,3498,6055)
print('edited rows',len(rows),'changed slots',changed,'internal candidates',extra_rows,'grammar union comparisons',unions,flush=True)


@cache
def fixed_rows(s,state):
    return sum(row_bits for other,row_bits in state_bits[s].items() if fixed(state,other))


# Scan each required comparison by bitsets. Retain each pair without a fixed witness.
remaining_pairs=[]
fixed_count=0
for r,(blk,expr,_,_) in enumerate(rows):
    required=block_bits[blk]
    for i,j in edges:
        if i==blk:
            required|=block_bits[j]
    required &= -1<<(r+1)
    unresolved=required
    for s,state in enumerate(expr):
        unresolved &= ~fixed_rows(s,state)
    fixed_count+=required.bit_count()-unresolved.bit_count()
    remaining_pairs.extend((r,z) for z in bits(unresolved))
assert (fixed_count,len(remaining_pairs))==(12863700,11766)
print('pairs required on each side',fixed_count+len(remaining_pairs),'fixed',fixed_count,'unresolved',len(remaining_pairs),flush=True)


def prefix(state):
    while gram[state][0]=='x':
        state=gram[state][1]
    op,*args=gram[state]
    assert op in ('markP','markQ','*')
    return op,widths[state]


def classify(i,j,roles):
    assert roles[i] in (P,Q) and roles[j] in (P,Q)
    return 0 if roles[i]==P else (1 if roles[j]==P else 2)


def sid(pool,role):
    assert 1<=pool<=18 and role in (P,Q)
    return 2*(pool-1)+role


def show_sig(sig):
    return tuple((1+v//2,'PQ'[v%2]) for v in sig)


def places(s,t,i,j,keys,g):
    # Addresses within one child copy on the right. A parent address is a reservation
    # local to this child, physical slot, policy, pool and occurrence number.
    slots={}
    private=0
    ranks=Counter()
    for pos,k in enumerate(keys):
        w=width(k)
        if pos==i or pos==j:
            slot=s if pos==i else t
            assert w<=(7,13,10)[slot]
            slots[pos]=('local',slot,w)
        elif k>=19:
            slots[pos]=('private',s,private,w)
            private+=1
        else:
            assert 1<=k<=18
            slots[pos]=('parent',s,g,k,ranks[k],w)
            ranks[k]+=1
    assert len({x[:-1] for x in slots.values()})==len(keys)
    assert len(keys)<=4 and private<=2 and sum(ranks.values())<=2
    return tuple(slots.values())


def groups_for(plan):
    grouped={}
    cases=Counter()
    classes={}
    placements={}
    for g,desc in enumerate(plan['couplings'],start=len(plan['policies'])):
        s,t=desc['slots']
        i,j,*bs=desc['query']
        keys=tuple(bs)
        assert 0<=s<3 and 0<=t<3 and s!=t
        assert len(keys)<=4 and 0<=i<len(keys) and 0<=j<len(keys) and i!=j
        assert all(1<=keys[u]<=9 for u in (i,j))
        addresses=places(s,t,i,j,keys,g)
        got={}
        assert len(desc['rows'])==4
        for row_id in desc['rows']:
            assert row_id not in grouped and 0<=row_id<len(rows)
            blk,expr,m,remaining=rows[row_id]
            p,sw=prefix(expr[s])
            q,tw=prefix(expr[t])
            assert (sw,tw)==(keys[i],keys[j])
            c={('markP','*'):0,('markQ','markP'):1,('markQ','markQ'):2}[p,q]
            assert set(m)==({s} if c==0 else {s,t})
            got[row_id]=(blk,c)
            grouped[row_id]=(g,c)
            placements[row_id]=addresses
        assert sorted(got.values())==[(0,0),(0,1),(1,2),(3,2)]
        # Enumerate admissible role vectors from the row-side rule, without using kappa.
        blocks=[set() for c in range(3)]
        for v in product(*[((PRIVATE,) if k>18 else (P,Q)) for k in keys]):
            membership=[v[i]==P, v[i]==Q and v[j]==P, v[i]==Q and v[j]==Q]
            assert sum(membership)==1 and membership[classify(i,j,v)]
            blocks[membership.index(True)].add(v)
        support=joint(keys)
        assert all(parts.intersection(support) for parts in blocks)
        assert sum(len(parts.intersection(support)) for parts in blocks)==len(support)
        classes[g]=tuple(parts.intersection(support) for parts in blocks)
        for x,y in combinations(got,2):
            if got[x][1]==got[y][1]:
                assert tuple(sorted((got[x][0],got[y][0])))==(1,3)
                continue
            assert placements[x]==placements[y]
            assert not (classes[g][got[x][1]]&classes[g][got[y][1]])
        parents=tuple(a[3] for a in addresses if a[0]=='parent')
        npriv=sum(a[0]=='private' for a in addresses)
        cases[npriv,parents]+=1
    return grouped,cases,classes,placements


def ordinary_widths(plan):
    result={}
    n=Counter()
    for g,opts in enumerate(plan['policies']):
        assert sum(m for m,*_ in opts)==PD and all(m>0 for m,*_ in opts)
        assert len(set(tuple(r[1:]) for r in opts))==len(opts)
        ids=set()
        for _,idx,*bs in opts:
            assert 1<=len(bs)<=4
            if idx==-1:
                assert len(bs)==1 and 1<=bs[0]<=18
                ids.add(('supply',width(bs[0])))
            else:
                assert 0<=idx<len(bs) and (len(bs)==1 or 1<=bs[idx]<=9)
                assert all(1<=x<=18 or x in privates for i,x in enumerate(bs) if i!=idx)
                ids.add(('ask',width(bs[idx])))
        result[g],=ids
        kind=result[g][0]
        n[kind]+=1
        n[kind+' entries']+=len(opts)
    assert max(map(len,plan['policies']))<=512
    return result,n


def row_tables(plan, added=False):
    ordinary,counts=ordinary_widths(plan)
    grouped,cases,classes,placements=groups_for(plan)
    g0=len(ordinary)
    assert g0+len(classes)<=192
    print('policies',dict(counts),'groups',len(classes),'affected',len(grouped),'(private count, parent pools)',dict(cases),flush=True)
    assert len(grouped)==4*len(classes)
    assert len(plan['left'])==len(plan['tags'])==len(plan['order'])==len(rows)
    result=[]
    for left in (True,False):
        tables=[defaultdict(dict) for _ in range(5)]
        tags=[]
        for r,(blk,expr,m,remaining) in enumerate(rows):
            order=plan['order'][r] if left else []
            assert len(order)==len(set(order)) and set(order).issubset(m)
            if not left and r in grouped:
                g,c=grouped[r]
                reqtags={s:(g,a) for s,(k,a) in m.items()}
                suppl=()
                requests=((g,c),)
            else:
                given=plan['left' if left else 'tags'][r]
                policies=dict(zip(sorted(m),given,strict=True))
                for s,g in policies.items():
                    assert ordinary[g]==('supply' if s in order else 'ask',m[s][0])
                suppl=tuple((s,policies[s],m[s][1]) for s in order)
                reqtags={s:(policies[s],m[s][1]) for s in sorted(m) if s not in order}
                requests=tuple(reqtags.values())
            assert len(requests)+len(suppl)<=2
            tags.append((reqtags,suppl))
            key=(tuple((g,role) for s,g,role in suppl),requests)
            tables[blk][key]=add(tables[blk][key],remaining)
        used=Counter()
        group_hits=Counter()
        for x,y in remaining_pairs:
            (a,u),(b,v)=tags[x],tags[y]
            for s in sorted(set(a)&set(b)):
                if a[s][0]==b[s][0] and a[s][1]!=b[s][1]:
                    used['ask'+str(s)]+=1
                    g=a[s][0]
                    if g>=g0:
                        assert not left and grouped[x][0]==grouped[y][0]==g
                        assert placements[x]==placements[y]
                        assert classes[g][grouped[x][1]].isdisjoint(classes[g][grouped[y][1]])
                        group_hits[g,s]+=1
                    break
            else:
                assert left,(x,y)
                for j,(p,q) in enumerate(zip(u,v)):
                    if p!=q:
                        assert p[:2]==q[:2],(x,y,p,q)
                        used['supply'+str(j)]+=1
                        break
                else:
                    raise AssertionError(('unwitnessed',x,y))
        if left:
            if added:
                assert used=={'ask1':348,'ask2':3300,'supply0':6210,'supply1':1908}
            else:
                assert used=={'ask1':352,'ask2':3304,'supply0':6210,'supply1':1900}
        else:
            assert used=={'ask0':5490,'ask1':919,'ask2':5357}
            for g,c in enumerate(plan['couplings'],start=g0):
                s,t=c['slots']
                assert (group_hits[g,s],group_hits[g,t])==(3,2)
        print('left' if left else 'right',tuple(map(len,tables)),dict(used),'group witnesses',sum(group_hits.values()),flush=True)
        result.append(tables)
    return result,classes

# Exact rounding. Cross-check the recurrence against direct substitution with
# denominator a^(5*70). This also tests the degree/radix bounds of the older proof.
def rounder(a):
    h=[10**350]
    for e in range(70):
        h.append((h[-1]*D**5)//a**5)
    denom=a**350
    nums=[D**(5*i)*a**(350-5*i) for i in range(71)]
    @cache
    def value(terms):
        assert terms and all(0<=e<=70 and 0<n<2**1024 for e,n in terms)
        answer=G*sum(h[e]*n for e,n in terms)//10**350
        direct=G*sum(nums[e]*n for e,n in terms)//denom
        assert answer==direct and answer>0
        return answer
    return lambda p:value(tuple(sorted(p.items())))


def request_choices(plan,classes,rnd,allowed=(3,)):
    # Each record has an integer d, a list of charged pool types (with repetitions),
    # and the second local type for the erroneous-demand control.
    reqs=defaultdict(list)
    supplies=defaultdict(list)
    def add_term(g,c,prob,poly,charges,ghost=None):
        d=(prob*rnd(poly)*prod(plan['x'][u] for u in charges))//(PD*D**len(charges))
        if d>0:
            reqs[g,c].append((d,charges,ghost))
    for g,opts in enumerate(plan['policies']):
        for prob,idx,*keys in opts:
            if idx==-1:
                assert G*prob%PD==0
                for role in (P,Q):
                    supplies[g,role].append((G*prob//PD,sid(keys[0],role)))
                continue
            for roles,p in joint(tuple(keys)).items():
                charges=tuple(sid(k,r) for pos,(k,r) in enumerate(zip(keys,roles)) if pos!=idx and k<=18)
                add_term(g,roles[idx],prob,p,charges)
    for g,coupling in enumerate(plan['couplings'],start=len(plan['policies'])):
        i,j,*keys=coupling['query']
        nvec=Counter()
        for roles,p in joint(tuple(keys)).items():
            c=classify(i,j,roles)
            assert roles in classes[g][c]
            charges=tuple(sid(k,r) for pos,(k,r) in enumerate(zip(keys,roles)) if pos not in (i,j) and k<=18)
            assert len(charges)<=1 and all(1+u//2 in allowed for u in charges)
            nvec[c]+=1
            add_term(g,c,PD,p,charges,sid(keys[j],roles[j]))
        assert all(len(reqs[g,c])==nvec[c]==len(classes[g][c]) for c in range(3))
    return supplies,reqs


def expand_one(table,supplies,reqs,rnd):
    # Multiplying one left result and one right result always contributes G^(4-r).
    # We retain every occurrence in the demand vector and count support before combining.
    totals=Counter()
    counts=Counter()
    demand=defaultdict(Counter)
    grouped_demand=defaultdict(Counter)
    wrong_local=defaultdict(Counter)
    paired_two=Counter()
    for (S,T),poly in table.items():
        assert len(S)+len(T)<=2
        pref=rnd(poly)*G**(2-len(S)-len(T))
        for offered in product(*(supplies[item] for item in S)):
            sigma=tuple(s for _,s in offered)
            m=pref*prod(n for n,_ in offered)
            for asked in product(*(reqs[item] for item in T)):
                weight=m*prod(d for d,_,_ in asked)
                assert weight>0
                counts[sigma]+=1
                totals[sigma]+=weight
                for (_,kind),(_,charges,ghost) in zip(T,asked,strict=True):
                    for t in charges:
                        demand[sigma][t]+=weight
                    if ghost is not None:
                        assert len(T)==1 and S==()
                        wrong_local[sigma][ghost]+=weight
                        for t in charges:
                            grouped_demand[sigma][t]+=weight
                        if kind in (1,2):
                            assert weight%G==0
                            paired_two[sigma]+=weight
    return totals,counts,demand,grouped_demand,wrong_local,paired_two


def check_plan(name, *, counts=None, pools=None, signatures=291):
    if pools is None:
        pools=(3,) if name=='rebalance' else ()
    plan=plans[name]
    claim=load('matching/'+name+'-totals')
    assert len(plan['x'])==len(plan['u'])==36 and min(plan['x']+plan['u'])>0
    assert plan['numerator']==claim['threshold']
    print('plan',name,'threshold numerator',plan['numerator'],flush=True)
    (left,right),classes=row_tables(plan,added=(name=='offers'))
    rnd=rounder(plan['numerator'])
    supplies,reqs=request_choices(plan,classes,rnd,pools)
    # Each left block occurs once in the outer pairing. The paired right block
    # has empty supply signature. Expand both sides separately, retaining type sums.
    V=Counter()
    J=0
    orders=defaultdict(Counter)
    wrong=defaultdict(Counter)
    dropped=defaultdict(Counter)
    two=Counter()
    for blk,rightblk in schemes:
        w,z,o,e,f,p=expand_one(left[blk],supplies,reqs,rnd)
        assert not e and not f and not p
        y,t,u,d,h,q=expand_one(right[rightblk],supplies,reqs,rnd)
        assert list(y)==[()]
        for sig,weight in w.items():
            V[sig]+=weight*y[()]
            J+=z[sig]*t[()]
            for parent,n in o[sig].items():
                orders[sig][parent]+=n*y[()]
            for parent,n in u[()].items():
                orders[sig][parent]+=weight*n
            for parent,n in d[()].items():
                dropped[sig][parent]+=weight*n
            for local,n in h[()].items():
                wrong[sig][local]+=weight*n
            two[sig]+=weight*q[()]
    if counts is None:
        counts={'paired':5986979,'rebalance':6250188}[name]
    assert J==counts
    assert len(V)==signatures and max(map(len,V))==2
    f0,*fs=[int(s,16) for s in claim['basis']]
    assert len(fs)==36
    C={s:(f0+sum(fs[j] for j in s))*D**(2-len(s))*prod(plan['u'][j] for j in s) for s in V}
    assert min(C.values())>0
    expected=Counter()
    actual=Counter()
    missing=Counter()
    phantom=Counter()
    Z=0
    two_weight=0
    for sig,v in V.items():
        weighted=C[sig]*v
        Z+=weighted
        for t in sig:
            expected[t]+=weighted
        for t,n in orders[sig].items():
            actual[t]+=C[sig]*n
        for t,n in dropped[sig].items():
            missing[t]+=C[sig]*n
        for t,n in wrong[sig].items():
            phantom[t]+=C[sig]*n
        two_weight+=C[sig]*two[sig]
    assert len(expected)==36 and min(expected.values())>0
    assert actual==expected and all(expected[t]==int(s,16) for t,s in enumerate(claim['demand']))
    assert hex(Z)==claim['total']
    sha=sha256(hex(Z).encode('ascii')).hexdigest()
    print('supports',J,len(V),'Z bits',Z.bit_length(),'digest',sha,flush=True)
    gains={}
    for sig in V:
        num,den=Z,C[sig]*G**6
        for t in sig:
            num*=expected[t]*D
            den*=(expected[t]+expected[t^1])*plan['x'][t]
        gains[sig]=10**35*(num-den)//den
    assert [gains[s] for s in sorted(gains)] == claim['gains']
    minimum=min(gains.values())
    print('36 positive exact balances; minimum gain',minimum,'attained at',
          [show_sig(s) for s,n in gains.items() if n==minimum],flush=True)
    assert minimum>10**23
    assert two_weight>0 and two_weight%G==0
    badZ=Z-two_weight+two_weight//G
    assert badZ<Z and actual+phantom!=expected
    assert len(phantom)==14 and all(n>0 for n in phantom.values())
    assert all(n>0 for n in missing.values())
    assert set(missing)=={sid(k,a) for k in pools for a in (P,Q)}
    print('controls: adding second local types breaks',len(phantom),
          'balances, removing grouped parent demand breaks',len(missing),
          'balances, omitting extra power of G changes Z by', (Z-badZ).bit_length(),'bits of integer difference',flush=True)
    return Z,J


def finite(z,j,signatures=291):
    assert 0<signatures<=333
    L=R=10**40
    height=10**24
    Dstar=2100
    assert Dstar==300+(6*3+2*3)*75
    assert 6*192*3<4096
    N=10**500*z
    assert N%z==0 and N%L==0 and 1+Fraction(1,L)+Fraction(147456,R)<2
    assert 2+Fraction(147456,L*R)<3
    assert Dstar*(3+2*height)<10**28
    Pstar=j+signatures+1
    assert Pstar<10**30
    # Lower partial sums for exp give all elementary upper bounds for logs used here.
    def exp_lower(x):
        term=Fraction(1)
        out=term
        for k in range(1,25):
            term*=Fraction(x,k)
            out+=term
        return out
    assert exp_lower(3)>19 and exp_lower(Fraction(7,5))>4 and exp_lower(6)>333
    assert exp_lower(Fraction(5,2))>10
    assert 1+2*R<10**41
    loss=Fraction(3,L)+Dstar*(Fraction(2,L)+Fraction(147456,R))*Fraction(7,5)+Fraction(147456,R)*(1+3*41)
    assert loss<Fraction(1,10**31)
    assert Fraction(1,10**12+1)>Fraction(1,10**13)
    assert 2*Pstar*L*(2*N.bit_length()+200*height)<N
    lower=(height-1)*(Fraction(1,10**13)-loss)-6-4*Dstar*Fraction(7,5)-1
    assert lower>10**10
    assert 10**40*10**10>10**28*Fraction(7,5)
    print('finite bounds: D(L,R) upper',loss,'log(W*)/S lower exceeds',int(lower),
          'n/S <=',Dstar*(3+2*height),flush=True)



def core():
    prev=plans['products']['numerator']
    assert prev==3258852020451*10**18
    for name,threshold in [('paired',3258852084906),('rebalance',3258852122977)]:
        new=plans[name]['numerator']
        assert new==threshold*10**18 and 3*D<prev<new<4*D
        assert 100*3**99*(new-prev)>D and new**100>prev**100 + D**100
        print('strict comparison at e=100, gap',Fraction(new-prev,D),flush=True)
        z,j=check_plan(name)
        finite(z,j)
        prev=new
    print('PASS grouped placement, pair tests, masses, balances, scores, finite bounds, comparisons',flush=True)


if __name__=='__main__':
    core()
