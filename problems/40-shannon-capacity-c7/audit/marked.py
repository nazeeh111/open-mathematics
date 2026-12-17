
"""Independent inspection of the 300-letter finite geometry.

The first scanner takes occupied binary cubes. The second scanner tests
physical and conditional witnesses for marked or plain 150-letter blocks.
Layer counts are packed using substitution at 2^1024.
"""
import sys
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
from collections import Counter,defaultdict
from hashlib import sha256
from math import prod,comb
import json,subprocess
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cubes import read,cells,seed,ten,cover,profile,rotate,inspectpairs

if not __debug__:raise RuntimeError('assertions required')
RADIX=1<<1024
HERE=Path(__file__).resolve().parents[1]/'marks'


def unpack(v,k):
    assert 0<v<=RADIX**k*7**(5*k)
    a={}
    i=0
    while v:
        v,t=divmod(v,RADIX)
        if t:a[i]=t
        i+=1
    assert max(a)<=k and sum(a.values())<=7**(5*k)<RADIX
    return a


def input_books(doc):
    f=doc['factors']
    assert [set(x) for x in f[:7]]==[seed[t] for t in 'BNADOHV']
    assert len(f)==217
    cubes=[cover(s) for s in f]
    cubes.append((1<<len(cells))-1)
    arrays=[a.to_bytes(8*((len(cells)+63)//64),'little') for a in cubes]
    stats=[]
    for v in f:
        pairs=[profile(rotate[x]) for x in v]
        one=sum(a!=b for a,b in pairs)
        sign=sum(a-b for a,b in pairs)
        assert all(a or b for a,b in pairs)
        stats.append((len(v),one,sign))
    stats.append((1,0,0))
    out={2:((ten[0]-ten[1])*RADIX**2,ten[1]*RADIX**2)}
    count=0
    for w,rows in doc['side'].items():
        k=int(w)
        assert all(len(r)==k for r in rows)
        hits=inspectpairs(arrays,rows,cubes=True)
        count+=sum(hits)
        v=[0,0]
        for r in rows:
            whole,single,parity=map(prod,zip(*(stats[i] for i in r)))
            assert (single-parity)%2==0
            t=(single-parity)//2
            fixed=k-r.count(len(f))
            v[0]+=(whole-t)<<(1024*fixed)
            v[1]+=t<<(1024*fixed)
        out[k]=tuple(v)
    assert count==63369790
    print('physical pairs',count,flush=True)
    return cubes,stats,out


def expressions(doc,cubes,books):
    # The value of a state is (width, alternatives, atom, parity, weight,
    # signed marker). A positive mark denotes Q. The slot is added later.
    S=[]
    @lru_cache(maxsize=None)
    def touch(x,y):
        p,a,u,e,v,h=S[x]
        q,b,w,f,z,i=S[y]
        assert p==q
        if x==y:return True
        if (e,f) in [(1,-1),(-1,1)]:return False
        if a and b:
            if len(a[0])!=len(b[0]):
                return any(touch(i[0],y) for i in a) if len(a[0])==1 else any(touch(x,i[0]) for i in b)
            if S[a[0][0]][0]!=S[b[0][0]][0]:return True
            return any(all(touch(m,n) for m,n in zip(r,s,strict=True)) for r in a for s in b)
        if a and len(a[0])==1:return any(touch(r[0],y) for r in a)
        if b and len(b[0])==1:return any(touch(x,s[0]) for s in b)
        if u and w and u[0]==w[0]=='seed':return bool(cubes[u[1]]&cubes[w[1]])
        if u and u[0] in ['Q','markQ'] and f==1:return False
        if w and w[0] in ['Q','markQ'] and e==1:return False
        if u and w and {u[0],w[0]}=={'P','Q'}:return False
        return True
    tally=0
    for n,raw in enumerate(doc['grammar']):
        op,*r=raw
        if op in ['+','x']:
            assert all(type(j)==int and 0<=j<n for j in r)
            rows=[[i] for i in r] if op=='+' else [r]
            assert r and (op=='+' or len(r)==2)
            assert (not any(S[j][5] for j in r) if op=='+' else not S[r[1]][5])
            width={sum(S[j][0] for j in row) for row in rows}
            k,=width
            parity={prod(S[j][3] for j in row) for row in rows}
            p=parity.pop() if len(parity)==1 else 0
            value=sum(prod(S[j][4] for j in row) for row in rows)
            for a,b in combinations(rows,2):
                assert not touch(a[0],b[0])
                tally+=1
            S.append((k,rows,None,p,value,S[r[0]][5]))
            continue
        k,=r
        assert type(k)==int
        p=tag=0
        if op=='seed':
            assert k in range(7)
            v=len(doc['factors'][k])*RADIX
            p=[0,1,-1,-1,0,0,0][k]
            k=1
        elif op in ('P','Q'):
            v=books[k][op=='Q']
        else:
            assert op=='*' or (op in ('markQ','markP') and k in range(1,10))
            v=1
            if op!='*':tag=k if op=='markQ' else -k
        S.append((k,None,raw,p,v,tag))
    assert all(0<s[0]<=30 for s in S)
    print('states',len(S),'internal tests',tally,flush=True)
    return S,touch


def triples(doc,S,touch,marked,allocation=None):
    need={(0,1),(0,3),(1,4),(2,3),(2,4)}
    assert tuple(map(tuple,doc['scheme']['rows']))==((0,0),(1,2),(2,3),(3,4),(4,1))
    required=lambda i,j: i==j or (min(i,j),max(i,j)) in need
    for (i,j),(a,b) in combinations(doc['scheme']['rows'],2):
        assert (i!=a and required(i,a)) or (j!=b and required(j,b))
    raw=[]
    value=[]
    if allocation:
        assert marked and len(allocation['tags'])==6329
        widths=[]
        for choices in allocation['policies']:
            k,={abs(seq[seq[1]+2]) for seq in choices}
            widths.append(k)
        seen=set()
    for group,xs in enumerate(doc['blocks']):
        totals=Counter()
        for a,b,q in xs:
            r,order=(b,q) if marked else (a,[])
            assert [S[x][0] for x in r]==[7,13,10]
            assert all(type(v)==int and 0<=v<len(S) for v in r)
            assert len(order)<=2 and sorted(order)==[j for j,x in enumerate(r) if S[x][5]]
            types=tuple((abs(S[r[j]][5]),int(S[r[j]][5]>0)) for j in order)
            if allocation:
                selected=allocation['tags'][len(raw)]
                assert len(selected)==len(types)
                for c,(k,role) in zip(selected,types):
                    assert 0<=c<len(widths) and widths[c]==k
                    seen.add(c)
                key=tuple((c,t[1]) for c,t in zip(selected,types))
            else:
                key=types
                selected=[0]*len(types)
            totals[key]+=prod(S[x][4] for x in r)
            tags=[(1 if q else -1)*(100*c+10*j+k) for c,j,(k,q) in zip(selected,order,types)]
            raw.append((group,r,tags+[0]*(2-len(tags))))
        value.append({s:unpack(v,30-sum(widths[k] if allocation else k for k,q in s))
                      for s,v in totals.items()})
    if allocation:assert seen==set(range(len(widths)))
    names=sorted({x for i,r,h in raw for x in r})
    ids={t:i for i,t in enumerate(names)}
    lines=[f'{len(raw)} {len(names)}']
    for i in range(5):lines.append(' '.join(str(int(required(i,j))) for j in range(5)))
    for x in names:
        lines.append(''.join('1' if S[x][0]!=S[y][0] or touch(x,y) else '0' for y in names))
    lines.extend(' '.join(map(str,(i,*map(ids.get,row),*tags))) for i,row,tags in raw)
    data=subprocess.check_output([str(Path(sys.argv[2]).resolve())],input=('\n'.join(lines)+'\n').encode())
    hist=list(map(int,data.split()))
    assert len(raw)==6329 and sum(hist)==comb(len(raw),2)
    kind='scheduled' if allocation else 'marked' if marked else 'ordinary'
    print(kind,hist,flush=True)
    return value



def systems(aux,occupancy,stats):
    """Use signed parity counts at one integer substitution point."""
    z=aux['atoms']
    order=sorted(z)
    rule=aux['binary']
    cross=set()
    phi={}
    for a in order:
        assert all(not occupancy[i]&occupancy[j] for i,j in combinations(z[a],2))
        for b in order:
            if all(not occupancy[i]&occupancy[j] for i in z[a] for j in z[b]):
                cross.add(a+b)
        phi[a]=tuple(RADIX*sum(stats[i][j] for i in z[a]) for j in range(3))
    base=phi,cross
    flip=aux['flip']
    switched={a:phi[flip[a]] for a in order},{flip[a]+flip[b] for a,b in cross}
    def combine(x,y):
        u,A=x
        v,B=y
        table={**u,'*':(1,0,0)}
        def apart(r,s):
            return r[0]+s[0] in A or r[1]+s[1] in B
        edges=set()
        result={}
        for a,p in rule.items():
            assert all(len(x)==2 for x in p)
            assert all(apart(r,s) for r,s in combinations(p,2))
            for b,q in rule.items():
                if all(apart(r,s) for r in p for s in q):edges.add(a+b)
            result[a]=tuple(sum(table[m][j]*v[n][j] for m,n in p) for j in range(3))
        return result,edges
    result={1:base}
    for i in range(2,8):result[i]=combine(result[i-1],switched)
    t=combine(switched,base)
    result[8]=combine(result[6],t)
    result[9]=combine(result[6],combine(t,base))
    return result


def frame_lists(doc,frames,update,expect=None):
    scheme=doc['scheme']
    codes={int(k):r.copy() for k,r in doc['auxiliary']['rowsets'].items()}
    if update:
        codes[4]=['ZVAB' if r=='NVAB' else r for r in codes[4]]
        assert 'ZVAB' in codes[4]
    widths=set(tuple(x[2:]) for x in scheme['right'])
    widths.update(tuple(x[1:]) for x in scheme['left'])
    widths.update((k,)*4 for k in range(1,10))
    out={}
    for w in sorted(widths if expect is None else expect):
        rows=codes[len(w)]
        assert all(len(x)==len(w) for x in rows)
        for x,y in combinations(rows,2):
            assert any(i+j in frames[k][1] for k,i,j in zip(w,x,y,strict=True))
        bins=Counter()
        for r in rows:
            amounts={():1}
            for k,x in zip(w,r,strict=True):
                total,single,signed=frames[k][0][x]
                assert (single-signed)%2==0
                q=(single-signed)//2
                amounts={seq+(j,):v*n for seq,v in amounts.items() for j,n in enumerate([total-q,q])}
            bins.update(amounts)
        out[w]={k:unpack(v,sum(w)) for k,v in bins.items() if v}
    if expect is None:assert len(out)==29
    return out


def stamp(local,plain,lists):
    body=[]
    for i,table in enumerate(local):
        for sig,p in table.items():
            for h,n in p.items():body.append(('marked',i,sig,h,n))
    for i,p in enumerate(plain):
        for h,n in p.items():body.append(('plain',i,(),h,n))
    for w,roles in lists.items():
        for seq,p in roles.items():
            for h,n in p.items():body.append(('list',w,seq,h,n))
    return sha256(json.dumps(sorted(body)).encode()).hexdigest()


def run():
    doc=read(HERE/'ingredients.json.gz')
    cubes,stats,sides=input_books(doc)
    S,hit=expressions(doc,cubes,sides)
    marked=triples(doc,S,hit,True)
    plain=[v[()] for v in triples(doc,S,hit,False)]
    aux=systems(doc['auxiliary'],cubes,stats)
    for updated in (False,True):
        b=frame_lists(doc,aux,updated)
        h=stamp(marked,plain,b)
        known=['d1ea1ab5914aa61b0fc989fcc05cf4864a6696189ab82652641b5e33fa60778a',
               '4291649a8ed2690d08e3253f4afc7e3e9b5c6f3ccc233b8cb1071479a9758d72']
        assert h==known[updated]
        print('profiles',updated,h,flush=True)
    from panels import census,serial
    expanded=census(doc['auxiliary'],aux,marked)
    digest=serial(expanded)
    assert digest=='9542a26c86c3d9b70d26c11449c3db20f8661d6dc31e1b07c68bb7bef32a9e24'
    print('groups',len(expanded),digest,flush=True)
    from stationary import short_lists,confirm
    allocation=read(HERE/'allocation.json')
    right=triples(doc,S,hit,True,allocation)
    requested={tuple(rule[2:]) for choices in allocation['policies']
               for rule in choices}
    lists=frame_lists(doc,aux,True,{w for w in requested if len(w)>1})
    lists.update(short_lists(doc,sides,unpack,requested))
    confirm(doc,marked,right,lists,expanded,allocation,read(HERE/'result.json'))


if __name__=='__main__':
    run()
