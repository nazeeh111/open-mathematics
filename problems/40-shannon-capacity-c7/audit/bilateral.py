#!/usr/bin/env python3
"""Check mixed blocks directly and substitute the proposed integer factors."""
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations,product
from math import prod
from pathlib import Path
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from marked import read, input_books, expressions, systems, unpack
from stationary import short_lists

if not __debug__:raise RuntimeError('assertions required')
ROOT=Path(__file__).resolve().parents[1]
G=10**45
DEN=10**30
P=10**42
T=list(product(range(1,19),range(2)))


def extras(plan,doc,frames):
    aux=doc['auxiliary']
    swap=aux['flip']
    product_rules=aux['binary']
    values,relations=frames[1]
    base={x:q[0] for x,q in values.items()}
    sizes={i:i for i in range(1,10)}
    for label,expr in enumerate(plan.get('private',[]),19):
        stack=[]
        assert isinstance(expr,str) and len(expr)<=43
        for c in expr:
            if c=='(':stack.append(None)
            elif c=='a':stack.append((1,base,relations))
            elif c=='b':
                f={x:base[swap[x]] for x in base}
                edges={x+y for x in base for y in base if swap[x]+swap[y] in relations}
                stack.append((1,f,edges))
            else:
                assert c==')'
                n,t,B=stack.pop()
                m,s,A=stack.pop()
                assert stack.pop() is None and m+n<=15
                def contact(p,q):
                    return p[0]+q[0] not in A and p[1]+q[1] not in B
                new={}
                relation=set()
                for key,words in product_rules.items():
                    assert not any(contact(i,j) for i,j in combinations(words,2))
                    new[key]=sum((1 if a=='*' else s[a])*t[b] for a,b in words)
                    for dest,other in product_rules.items():
                        if not any(contact(i,j) for i,j in product(words,other)):
                            relation.add(key+dest)
                stack.append((n+m,new,relation))
        (k,f,edges),=stack
        frames[label]={x:(w,0,0) for x,w in f.items()},edges
        sizes[label]=k
    return sizes


def joint_sequences(doc,frames,expected,sizes,quartets=False):
    out={}
    for w in sorted(expected):
        rows=doc['auxiliary']['rowsets'][str(len(w))]
        strings=[('ZVAB' if x=='NVAB' else x) for x in rows]
        if quartets and len(w)==4:
            strings[strings.index('VVNV')]='HVFV'
            if w[-1]>18:
                strings.remove('HADH')
                strings[strings.index('VADB')]='VAD*'
                assert len(strings)==28
            else:
                strings[strings.index('NVNA')]='NVFA'
                strings[strings.index('ZVVV')]='NVHV'
                assert len(strings)==29
        total=sum(sizes[k] for k in w)
        assert total<=60 and all(len(x)==len(w) for x in strings)
        for r,s in combinations(strings,2):
            assert any(x+y in frames[k][1] for x,y,k in zip(r,s,w,strict=True))
        entries={}
        for r in strings:
            seq=[]
            for k,x in zip(w,r,strict=True):
                if x=='*':
                    assert k>=19 and quartets and len(seq)==3
                    seq.append([1,0])
                    continue
                count,pure,signed=frames[k][0][x]
                q,rem=divmod(pure-signed,2)
                assert not rem and 0<=q<=count
                seq.append([count-q,q])
            entries[r]=seq
        assert len(entries)==len(strings)
        out[w]={}
        for a in product(*[(0,) if k>18 else (0,1) for k in w]):
            value=sum(prod(p[z] for p,z in zip(row,a,strict=True))
                      for row in entries.values())
            if value:out[w][a]=unpack(value,total)
    return out


def check_policies(plan):
    inventory=[]
    actions={}
    variants=plan.get('private',[])
    assert len(variants)<=512
    limit=18+len(variants) if variants else 27
    policies=plan['policies']
    assert 0<len(policies)<=192
    for rows in policies:
        assert 0<len(rows)<=512 and sum(r[0] for r in rows)==P
        kinds=set()
        for n,j,*w in rows:
            assert n>0 and all(type(i)==int for i in [n,j,*w])
            if j==-1:
                k,=w
                assert k in range(1,19)
            else:
                assert 0<=j<len(w)<=4
                if len(w)>1:
                    assert min(w)>0 and max(w)<=limit and w[j]<=9
                    actions[tuple(w)]=tuple(m if m>=19 and variants else 1+(m-1)%9 for m in w)
                else:
                    assert -9<=w[0]<0 or 0<w[0]<10 or 11<=w[0]<=18
                    actions[tuple(w)]=tuple(w)
                k=abs(w[j])
            kinds.add((j==-1,k-9 if k>9 else k))
        it,=kinds
        inventory.append(it)
    assert len(policies)+len(plan.get('couplings',[]))<=192
    for pair in plan.get('couplings',[]):
        u,v=pair['slots']
        s,t,*z=pair['query']
        assert all(type(i)is int for i in [u,v,s,t,*z])
        assert {u,v}<=set(range(3)) and u!=v
        assert 0<=s<len(z)<=4 and 0<=t<len(z) and s!=t
        assert 1<=min(z)<=max(z)<=limit and z[s]<=9 and z[t]<=9
        actions[tuple(z)]=tuple(x if x>=19 else 1+(x-1)%9 for x in z)
    return inventory,actions


def closed_books(doc,plan,frames,sizes,books,changes):
    """Check positions by traversing each used root with its absolute origin."""
    if 'closed' not in plan:
        return books
    first,second=plan['closed']
    # Treat the complete main part of one side as a tape of thirty
    # five-letter groups. Both permitted terminals start at offset 7+9.
    changed={(side,u):v for side,u,v in changes}
    seen=Counter()
    from functools import lru_cache
    @lru_cache(maxsize=None)
    def width(x):
        op,*w=doc['grammar'][x]
        if op=='x':return sum(map(width,w))
        if op=='+':return width(w[0])
        return 1 if op=='seed' else w[0]

    @lru_cache(maxsize=None)
    def traverse(index,pos):
        name,*arg=doc['grammar'][index]
        if name=='+':return max(traverse(w,pos) for w in arg)
        if name=='x':
            u,v=arg
            return traverse(u,pos)+traverse(v,pos+width(u))
        if name in ('P','Q'):
            assert pos==16 and arg in ([2],[3])
            seen[name,arg[0]]+=1
            return 1
        return 0
    used=Counter()
    for block in doc['blocks']:
        for _,states,_ in block:
            w=[changed.get((d,a),a) for d,a in enumerate(states)]
            assert list(map(width,w))==[7,13,10]
            m=sum(traverse(a,pos) for a,pos in zip(w,[0,7,20],strict=True))
            assert m<=1
            used[m]+=1
    assert len(seen)==4
    print('closed positions',dict(used),'start',16,flush=True)
    from marked import RADIX
    result=books.copy()
    for k,query in enumerate((first,second),2):
        idx,*indices=query
        assert all(type(j)==int for j in query)
        assert 2<=len(indices)<=4 and 0<=idx<len(indices)
        assert [t for t in indices if t<=18]==[k] and indices[idx]==k
        assert sum(sizes[t] for t in indices)-k<=40
        data=joint_sequences(doc,frames,[tuple(indices)],sizes,plan.get('quartets'))[tuple(indices)]
        value=[0,0]
        for labels,profile in data.items():
            assert sum(labels)==labels[idx]
            value[labels[idx]]+=sum(amt*RADIX**deg for deg,amt in profile.items())
        assert min(value)>0
        result[k]=tuple(value)
    return result


def structure(doc,S,touch,plan,keys,changes):
    graph={(0,1),(0,3),(1,4),(2,3),(2,4)}
    links=doc['scheme']['rows']
    assert links==[[0,0],[1,2],[2,3],[3,4],[4,1]]
    for (a,b),(i,j) in combinations(links,2):
        assert tuple(sorted([a,i])) in graph or tuple(sorted([b,j])) in graph
    table={}
    for j,x,y in changes:
        assert j in range(3) and S[x][0]==S[y][0] and S[y][5] and (j,x) not in table
        table[j,x]=y
    assert len(table)==46
    hist=[]
    paired={}
    for h,rec in enumerate(plan.get('couplings',[]),len(keys)):
        assert rec['rows']
        for i in rec['rows']:
            assert type(i)is int and i not in paired and 0<=i<6329
            paired[i]=(h,rec)
    pair_cases=Counter()
    free=[k for _,k in keys]
    for pair in plan.get('couplings',[]):
        i,j,*w=pair['query']
        free.append(w[i]+w[j])
    if 'order' in plan:
        assert type(plan['order']) is list and len(plan['order'])==6329
    blocks=[[],[]]
    for b,cells in enumerate(doc['blocks']):
        bins=[Counter(),Counter()]
        for _,raw,order in cells:
            row=[table.get((j,t),t) for j,t in enumerate(raw)]
            assert [S[t][0] for t in row]==[7,13,10]
            slots=[i for i,x in enumerate(row) if S[x][5]]
            if 'order' in plan:
                order=plan['order'][len(hist)]
                assert isinstance(order,list) and all(type(i)==int for i in order)
            assert len(slots)<=2 and len(set(order))==len(order) and set(order)<=set(slots)
            tests=[]
            for side,which in enumerate(('left','tags')):
                ids=dict(zip(slots,plan[which][len(hist)],strict=True))
                gives=order if side==0 else []
                flags=[0]*3
                stamp={}
                for j,k in ids.items():
                    assert type(k) is int and 0<=k<len(keys)
                    sign=S[row[j]][5]
                    assert keys[k]==(j in gives,abs(sign))
                    stamp[j]=(k,int(sign>0))
                    if j not in gives:flags[j]=(k+1)*(1 if sign>0 else -1)
                inputs=tuple(stamp[j] for j in gives)
                jobs=tuple(stamp[j] for j in slots if j not in gives)
                if side==1 and len(hist) in paired:
                    h,rec=paired[len(hist)]
                    u,v=rec['slots']
                    a,c,*dim=rec['query']
                    signs=[S[x][5] for x in row]
                    assert abs(signs[u])==dim[a] and u in slots
                    if signs[u]<0:
                        assert slots==[u]
                        # Expand only deterministic concatenations. A leading
                        # union cannot be exchanged for an unmarked word.
                        f=S[row[v]]
                        while f[1]:
                            assert len(f[1])==1 and len(f[1][0])==2
                            f=S[f[1][0][0]]
                        assert list(f[2])==['*',dim[c]]
                        state=0
                    else:
                        assert sorted([u,v])==slots and abs(signs[v])==dim[c]
                        state=1 if signs[v]<0 else 2
                    pair_cases[state]+=1
                    assert sum(bool(s) for s in flags)==len(slots)
                    for t in slots:flags[t]=h+1 if signs[t]>0 else -h-1
                    jobs=((h,state),)
                nums=[(1000*(s+1)+ids[s]+1)*(1 if S[row[s]][5]>0 else -1) for s in gives]
                tests+=nums+[0]*(2-len(nums))+flags
                bins[side][inputs,jobs]+=prod(S[x][4] for x in row)
            hist.append((b,row,tests))
        for v,group in zip(blocks,bins):
            v.append({(a,c):unpack(z,(70 if 'closed' in plan else 30)-sum(free[u] for u,t in a+c))
                      for (a,c),z in group.items()})
    assert len(hist)==len(plan['left'])==len(plan['tags'])==6329
    if paired:
        assert sum(pair_cases.values())==len(paired)
        print('paired rows by class',dict(pair_cases),flush=True)
    states=sorted({x for _,w,_ in hist for x in w})
    ix={v:i for i,v in enumerate(states)}
    lines=[f'{len(hist)} {len(states)}']
    for x in states:
        lines.append(''.join('1' if S[x][0]!=S[y][0] or touch(x,y) else '0' for y in states))
    for k,r,s in hist:
        lines.append(' '.join(map(str,[k,*map(ix.get,r),*s])))
    data=('\n'.join(lines)+'\n').encode()
    scans=subprocess.check_output([str(Path(sys.argv[2]).resolve())],input=data)
    counts=[list(map(int,line.split())) for line in scans.decode().splitlines()]
    assert len(counts)==2 and all(sum(z)==12875466 for z in counts)
    print('pair scans',counts,'table sizes',[list(map(len,h)) for h in blocks],flush=True)
    return blocks


def numbers(plan,tables,books,claim,links):
    cutoff=plan['numerator']
    assert 3*DEN<cutoff<4*DEN and cutoff==claim['threshold']
    if 'couplings' in plan:
        previous=3258852084906 if len(plan['couplings'])>33 else 3258852020451
        assert cutoff**100>(previous*10**18)**100+DEN**100
    if 'order' in plan:
        old=3258851323302*10**18
        assert cutoff>old and cutoff**100>old**100+DEN**100
    if 'closed' in plan:
        assert cutoff**100>(3258851396575*10**18)**100+DEN**100
    if 'quartets' in plan:
        assert plan['quartets']==2 and cutoff**100>(3258851873685*10**18)**100+DEN**100
    assert len(plan['x'])==len(plan['u'])==36
    price=dict(zip(T,plan['x']))
    u=dict(zip(T,plan['u']))
    assert all(type(k) is int and 0<k<2*DEN for k in plan['x']+plan['u'])
    # Common denominator instead of a grid of lower powers.
    cap=70 if 'closed' in plan else 60
    powers=[DEN**(5*d)*cutoff**(5*(cap-d)) for d in range(cap+1)]
    def wt(poly):return G*sum(powers[i]*v for i,v in poly.items())//powers[0]
    pay=Counter()
    places=defaultdict(list)
    need=defaultdict(Counter)
    alternatives=Counter()
    for g,policy in enumerate(plan['policies']):
        for n,j,*w in policy:
            if j<0:
                for a in range(2):places[g,a].append(((w[0],a),n*1000))
                continue
            for roles,d in books[tuple(w)].items():
                rest=[(k,a) for i,(k,a) in enumerate(zip(w,roles,strict=True)) if i!=j and k<19]
                num=n*wt(d)*prod(price[k] for k in rest)//(P*DEN**len(rest))
                assert num>0
                group=g,roles[j]
                pay[group]+=num
                alternatives[group]+=1
                for z in rest:need[group][z]+=num

    for h,record in enumerate(plan.get('couplings',[]),len(plan['policies'])):
        f,g,*z=record['query']
        for roles,d in books[tuple(z)].items():
            group=(h,0 if roles[f]==0 else 1+roles[g])
            rest=Counter((c,r)for i,(c,r)in enumerate(zip(z,roles,strict=True))if i!=f and i!=g and c<=18)
            num=wt(d)*prod(price[c]**n for c,n in rest.items())//DEN**sum(rest.values())
            assert num>0
            pay[group]+=num
            alternatives[group]+=1
            for i,n in rest.items():need[group][i]+=n*num
    basis=[int(w,16) for w in claim['basis']]
    assert len(basis)==37 and basis[0]>0
    offset=dict(zip(T,basis[1:],strict=True))
    def multiplier(sig):
        assert len(sig)<=2
        v=basis[0]+sum(offset[t] for t in sig)
        assert v>0
        return v*DEN**(2-len(sig))*prod(u[t] for t in sig)
    # A block contributes its integer mass and the ordered requests
    # actually placed. Use only its explicit terms of positive weight.
    def expand(cell):
        for (S,A),p in cell.items():
            x=wt(p)*G**(2-len(S)-len(A))*prod(pay[g] for g in A)
            if not x:continue
            assert all(places[h] for h in S)
            for t in product(*(places[h] for h in S)):
                y=x*prod(c for r,c in t)
                yield tuple(r for r,c in t),A,y
    L,R=tables
    left=Counter()
    right=Counter()
    tiny=large=0
    for i,j in links:
        frontier=[(sig,ask,w*multiplier(sig)) for sig,ask,w in expand(L[i])]
        backs=list(expand(R[j]))
        assert all(not s for s,_,_ in backs)
        front=sum(w for _,_,w in frontier)
        back=sum(w for _,_,w in backs)
        for sig,A,w in frontier:
            left[sig]+=w*back
            for g in A:right[g]+=w*back
        for _,A,w in backs:
            for g in A:right[g]+=front*w
        tiny+=len(frontier)*len(backs)
        large+=prod(sum(prod(alternatives[t] for t in A) for _,A,_ in hist)
                    for hist in (frontier,backs))
    supplies=Counter()
    for s,m in left.items():
        for k in s:supplies[k]+=m
    orders=Counter()
    for g,v in right.items():
        q,r=divmod(v,pay[g])
        assert not r
        for k,n in need[g].items():orders[k]+=q*n
    assert supplies==orders and list(map(supplies.get,T))==[int(h,16) for h in claim['demand']]
    assert set(T)==set(supplies) and min(supplies.values())>0
    Z=sum(left.values())
    assert 0<sum(supplies.values())<2*Z and Z==int(claim['total'],16)
    print('choices',tiny,'expanded',large,'balances',len(supplies),flush=True)
    gains={}
    for s in sorted(left):
        top=Z
        bot=multiplier(s)*G**6
        for k,a in s:
            top*=DEN*supplies[k,a]
            bot*=price[k,a]*(supplies[k,0]+supplies[k,1])
        assert top*10**12>bot*(10**12+1)
        gains[s]=(top*10**35)//bot-10**35
    assert list(gains.values())==claim['gains']
    print('total SHA-256',sha256(hex(Z).encode()).hexdigest(),flush=True)
    print('PASS',cutoff,len(gains),'gain floors',min(gains.values()),min(gains,key=gains.get))


def run():
    assert len(sys.argv) in (3,5)
    folder=ROOT/'matching'
    plan=read(Path(sys.argv[3]) if len(sys.argv)==5 else folder/'both-plan.json')
    edits=read(folder/'slots.json')
    spec,physical=check_policies(plan)
    doc=read(ROOT/'marks'/'ingredients.json.gz')
    cubes,stats,books=input_books(doc)
    if 'atoms' in plan:
        from cubes import cover,profile,rotate
        keys='ABDFHNVWXYZ'
        assert set(plan['atoms'])==set(keys)
        code=[plan['atoms'][s] for s in keys]
        covers=[cover(w) for w in code]
        signatures=[]
        for w in code:
            colors=[profile(rotate[x]) for x in w]
            assert all(a or b for a,b in colors)
            signatures.append((len(w),sum(a!=b for a,b in colors),sum(a-b for a,b in colors)))
        aux=dict(doc['auxiliary'],atoms={c:[keys.index(c)] for c in keys})
        frames=systems(aux,covers,signatures)
    else:frames=systems(doc['auxiliary'],cubes,stats)
    if 'refinement' in plan:
        from signed import measured
        frames=measured(plan,frames)
    dims=set(physical.values())
    sizes=extras(plan,doc,frames)
    revised=closed_books(doc,plan,frames,sizes,books,edits)
    states,contact=expressions(doc,cubes,revised)
    tables=structure(doc,states,contact,plan,spec,edits)
    joint=joint_sequences(doc,frames,{w for w in dims if len(w)>1},sizes,plan.get('quartets'))
    joint.update(short_lists(doc,books,unpack,{w for w in dims if len(w)==1 and w[0]<=9}))
    for w in dims:
        if len(w)!=1 or w[0]<10:continue
        k=w[0]-9
        p,q=1,0
        for _ in range(k):p,q=322*p+45*q,45*p+322*q
        joint[w]={(0,):{k:p},(1,):{k:q}}
    assert set(joint)==dims
    arrays={z:joint[k] for z,k in physical.items()}
    print('joint lists',len(arrays),len(joint),'classes',
          sum(map(len,arrays.values())),sum(map(len,joint.values())),flush=True)
    claim=read(Path(sys.argv[4]) if len(sys.argv)==5 else folder/'both-totals.json')
    numbers(plan,tables,arrays,claim,doc['scheme']['rows'])


if __name__=='__main__':run()
