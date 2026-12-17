"""Second checker. Build all translated cubes and examine every pair of rows."""
from pathlib import Path
from itertools import product,combinations,chain
from functools import lru_cache
from collections import Counter,defaultdict
from array import array
from math import prod,comb
import json,gzip,subprocess,struct,sys
here=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
data=here.parent/'data'
scanner=Path(sys.argv[1]).resolve()
def read(p):
    b=p.read_bytes()
    return json.loads(gzip.decompress(b) if b.startswith(b'\x1f\x8b') else b)
def inspectpairs(mat,rows,*,cubes=False):
    n=len(rows)
    w=len(rows[0])
    l=len(mat)
    assert all(len(row)==w for row in rows)
    assert 0<l<=65536 and all(0<=x<l for row in rows for x in row)
    body=struct.pack('=III',n,w,l)+b''.join(mat)+array('H',chain.from_iterable(rows)).tobytes()
    cmd=[scanner,'--cubes'] if cubes else [scanner]
    result=subprocess.run(cmd,input=body,stdout=subprocess.PIPE,check=True)
    hist=list(map(int,result.stdout.split()))
    assert len(hist)==w and sum(hist)==comb(n,2)
    return hist
def packed(a,b,c,d,e):
    return (a%7)+7*((b%7)+7*((c%7)+7*((d%7)+7*(e%7))))
def cells_and_images():
    area,images_a,images_b=[],[],[]
    for e,d,c,b,a in product(range(7),repeat=5):
        assert len(area)==packed(a,b,c,d,e)
        area.append(tuple(packed(*pt) for pt in product(*[(x,x+1) for x in [a,b,c,d,e]])))
        images_a.append(packed(a,2-c,e,b,2-d))
        images_b.append(packed(2-b,d,a,2-c,e))
    assert len(set(images_a))==len(set(images_b))==7**5
    return area,images_a,images_b
cells,rotate,alter=cells_and_images()
squares=[sum(1<<c for c in p) for p in cells]
def cover(points):
    occupied=0
    for x in points:
        assert type(x)==int and 0<=x<len(cells)
        occupied|=squares[x]
    assert occupied.bit_count()==32*len(points)>0
    return occupied
def seeds():
    bz=read(data/'bpz_seed.json')
    O={p for p,q in bz['private_pairs']}
    B=set(bz['I0'])-O
    H,V=map(set,(bz['PH'],bz['PV']))
    U=set(bz['X'])
    cover(bz['I0'])
    cover(bz['X'])
    occupied_v,occupied_h=cover(V),cover(H)
    A={x for x in U if squares[x]&occupied_v}
    D={x for x in U if squares[x]&occupied_h}
    assert A.isdisjoint(D)
    N=U-A-D
    return dict(B=B,N=N,A=A,D=D,O=O,H=H,V=V)
seed=seeds()
occ={k:cover(f) for k,f in seed.items()}
@lru_cache(maxsize=None)
def profile(x):
    return (bool(squares[x]&occ['N']),bool(squares[x]&(occ['A']|occ['D'])))
rules=read(data/'rules.json')
def ten_volume():
    ten=set()
    for tag in ['O','B']:
        for i,j in rules['S2a'][tag]:
            for x,y in product(seed[i],seed[j]):
                a,b=alter[x],alter[y]
                assert (a,b) not in ten
                ten.add((a,b))
    assert len(ten)==134753
    plus=set(); minus=set()
    for line in (data/'exchanges.txt').read_text().splitlines():
        if not line.strip() or line.startswith('#'): continue
        tag,a,b=line.split()
        assert tag in {'+','-'}
        y=(int(a),int(b))
        assert 0<=min(y) and max(y)<len(cells)
        dst=plus if tag=='+' else minus
        assert y not in dst
        dst.add(y)
    assert len(plus)==len(minus)==272 and minus<=ten and plus.isdisjoint(ten)
    ten.difference_update(minus)
    ten.update(plus)
    # All 2^10 copies of every word must occupy different cells.
    suffix=defaultdict(int)
    inside=0
    for a,b in ten:
        suffix[a]|=squares[b]
        inside+=any(x and y for x,y in zip(profile(a),profile(b)))
    space=defaultdict(int)
    for prefix,suffixbits in suffix.items():
        for k in cells[prefix]: space[k]|=suffixbits
    volume=sum(x.bit_count() for x in space.values())
    assert volume==1024*len(ten)
    print('ten',volume,len(ten),len(ten)-inside,flush=True)
    return len(ten),len(ten)-inside
ten=ten_volume()
def side_books(doc):
    areas=[cover(f) for f in doc['factors']]
    # Every bit is a physical cube cell. Intersections are tested the first
    # time a pair is needed. The byte order is irrelevant for bitwise AND.
    bitmaps=[a.to_bytes(8*((7**5+63)//64),'little') for a in areas]
    stats=[]
    for f in doc['factors']:
        profiles=[profile(rotate[x]) for x in f]
        touch=sum(a or b for a,b in profiles)
        unique=sum(a!=b for a,b in profiles)
        sign=sum(a-b for a,b in profiles)
        stats.append((len(f),touch,unique,sign))
    sums={'2':ten}
    np=0
    for key,rows in doc['books'].items():
        assert int(key.split(',')[0])==len(rows[0])
        assert all(type(x)==int and 0<=x<len(areas) for row in rows for x in row)
        live=sorted(set(chain.from_iterable(rows)))
        ids={x:i for i,x in enumerate(live)}
        hist=inspectpairs([bitmaps[x] for x in live],
                          [[ids[x] for x in row] for row in rows],cubes=True)
        np+=sum(hist)
        J=Q=0
        for row in rows:
            T,U,V,W=map(prod,zip(*(stats[i] for i in row)))
            assert (V-W)%2==0
            # Outside iff a zero-choice coordinate or unique choices of odd parity.
            J+=T
            Q+=T-U+(V-W)//2
        print('side',key,len(rows),J,Q,hist,flush=True)
        sums[key]=(J,Q)
    print('factorpairs',sum(comb(len(f),2) for f in doc['factors']),'sidepairs',np,flush=True)
    return sums
def ordered_contacts(doc):
    # A close pair with a pure left letter must preserve its parity
    # whenever the other blocks could also meet. Test this by translates
    # of the binary cube, independently of the inclusion calculation.
    links=set(map(tuple,doc.get('links',[])))
    if not links: return links
    @lru_cache(maxsize=None)
    def colors(i):
        area=[0,0,0]
        for x in doc['factors'][i]:
            a,b=profile(rotate[x])
            assert a or b
            area[2 if a and b else int(b)] |= squares[x]
        return area[0],area[1],area[2],area[0]|area[1]|area[2]
    @lru_cache(maxsize=None)
    def compare(i,j):
        e,o,b,x=colors(i)
        f,p,c,y=colors(j)
        return bool(x&y), bool(e&(p|c) or o&(f|c))
    for a,b in sorted(links):
        left,right=doc['books'][a],doc['books'][b]
        # Intersect the possible contacts on all aligned axes. Only
        # pairs surviving that intersection require the tint test.
        plans=[]
        for col in zip(*right,strict=True):
            occupied=defaultdict(int)
            for j,s in enumerate(col):
                occupied[s] |= 1<<j
            plans.append(occupied)
        @lru_cache(maxsize=None)
        def contact(axis,i):
            return sum(m for j,m in plans[axis].items() if colors(i)[3]&colors(j)[3])
        hits=0
        for r in left:
            active=-1
            for axis,i in enumerate(r):
                active &= contact(axis,i)
            while active:
                bit=active&-active
                s=right[bit.bit_length()-1]
                active^=bit
                hits+=1
                assert all(compare(i,j)==(True,False) for i,j in zip(r,s,strict=True)),('bad direction',a,b,r,s)
        contact.cache_clear()
        print('ordered contacts',a,b,len(left)*len(right),hits,flush=True)
    return links


def forest_check(doc,mass,depth,parity,special,hit,merge):
    instructions=doc['instructions']
    result=doc['result']
    names=[]
    pairs=0
    for index,step in enumerate(instructions['nodes']):
        if type(step[0])==str:
            op,v=step
            if op=='star':
                assert type(v)==int and 0<v<350 and v%5==0
                key=('forest-hole',v)
                depth[key]=v//5
                parity[key]=None
                special[key]=key
                mass[key]=1<<(1024*(v//5))
            elif op=='base':
                assert type(v)==int and v in range(7)
                key=('seed','BNADOHV'[v])
            else:
                assert op in ('inside','outside') and (op,v) in special
                key=(op,v)
        else:
            assert all(all(type(i)==int and 0<=i<len(names) for i in row) for row in step)
            rows=[tuple(names[i] for i in row) for row in step]
            w=sum(depth[z] for z in rows[0])
            key=merge(('forest-state',index),w,rows)
            pairs+=comb(len(rows),2)
        names.append(key)
    outer=instructions['rows']
    assert len(names)==result['nodes'] and len(outer)==result['rows']
    assert pairs==result['internal_pairs']
    assert all([depth[names[i]] for i in row]==[8,16,11]*2 for row in outer)
    ids=sorted(set(chain.from_iterable(outer)))
    items=[names[i] for i in ids]
    assert all(0<=i<len(names) for i in ids)
    tab=[bytes(int(depth[x]!=depth[y] or hit(x,y)) for y in items) for x in items]
    assert tab==[bytes(r) for r in zip(*tab)]
    full=inspectpairs(tab,[[ids.index(x) for x in row] for row in outer])
    assert full==result['histogram'] and sum(full)==comb(len(outer),2)
    price=sum(prod(mass[names[i]] for i in row) for row in outer)
    coeff=[]
    while price:
        price,z=divmod(price,1<<1024)
        coeff.append(z)
    assert sum(coeff)<=7**350<1<<1024 and len(coeff)<=70
    assert {str(5*h):str(z) for h,z in enumerate(coeff) if z}==result['coefficients']
    def margin(v,q):
        s=-1
        for k in range(69,-1,-1):
            s=s*v**5+q**(350-5*k)*(coeff[k] if k<len(coeff) else 0)
        return s
    v=int(result['lower'].replace('.',''))
    assert margin(v,10**36)>0>margin(v+1,10**36)
    q=v//10**6
    assert 10**32*margin(q,10**30)>=70*q**350
    assert 367*10**150<=q**5 and (10**32+70)*q**350 <= 2*10**32*(367*10**150)**70
    print('PASS forest',result['lower'],'graph',len(names),len(outer),'terms',len(result['coefficients']),
          'outer histogram',full,'internal',pairs,flush=True)


def nested_check(base,cert,mass,depth,parity,special,expands,codes,hit,merge):
    # Evaluate the generating polynomial at 2^1024 per five free
    # positions. At most 7^350 separated templates can occur at all
    # because filling every hole with 0 embeds them in ordinary words.
    bits=1024
    radix=1<<bits
    assert 7**350<radix
    def hole(w):
        key=('hole',w)
        if key not in mass:
            mass[key]=radix**w
            parity[key]=None
            special[key]=key
            depth[key]=w
        return key
    instructions=base['instructions']['rows']
    rows=[[hole(w) if a==-1 else codes[a] for w,a in zip((8,16,11)*2,r,strict=True)]
          for r in instructions]
    covered=set()
    stats=Counter()
    def prune(t,paths):
        if not paths:return t
        if () in paths:
            assert len(paths)==1 and t in special and t[0] in {'inside','outside'}
            stats[t[0]]+=1
            return hole(depth[t]) if t[0]=='inside' else None
        assert t in expands
        branches=expands[t]
        for index in paths:
            i,j=index[0]
            assert i in range(len(branches)) and j in range(len(branches[i]))
        selected=[]
        for i,r in enumerate(branches):
            z=tuple(prune(x,{p[1:] for p in paths if p[0]==(i,j)}) for j,x in enumerate(r))
            if None not in z:selected.append(z)
        if not selected:return None
        stats['nodes']+=1
        stats['internal_pairs']+=comb(len(selected),2)
        return merge(('nested',stats['nodes']),depth[t],selected)
    for j,k,paths,use in cert['instructions']:
        assert type(j)==type(k)==int and j in range(6) and k in range(len(codes))
        ops=set()
        for p in paths:
            assert p and len(p)%2==0 and all(type(x)==int and x>=0 for x in p)
            ops.add(tuple(zip(p[::2],p[1::2],strict=True)))
        assert len(ops)==len(paths) and ops and use
        v=prune(codes[k],ops)
        assert v is not None
        for i in use:
            assert type(i)==int and i in range(len(rows)) and (i,j) not in covered
            assert instructions[i][j]==k
            covered.add((i,j))
            rows[i][j]=v
    assert all([depth[x] for x in t]==[8,16,11]*2 for t in rows)
    kinds=list(dict.fromkeys(chain.from_iterable(rows)))
    ids={x:i for i,x in enumerate(kinds)}
    relation=[bytes(depth[x]!=depth[y] or hit(x,y) for y in kinds) for x in kinds]
    assert relation==[bytes(c) for c in zip(*relation)]
    count=inspectpairs(relation,[tuple(ids[x] for x in t) for t in rows])
    assert sum(count)==comb(len(rows),2)
    val=sum(prod(mass[i] for i in r) for r in rows)
    coeff=[]
    while val:
        val,c=divmod(val,radix)
        coeff.append(c)
    assert len(coeff)<=70 and sum(coeff)<=7**350
    result=cert['result']
    assert {str(5*i):str(c) for i,c in enumerate(coeff) if c}==result['coefficients']
    def f(n,b):
        a=n**5
        z=b**5
        y=-1
        for i in range(1,71):
            y=y*a+z**i*(coeff[70-i] if len(coeff)>70-i else 0)
        return y
    u=int(result['lower'].replace('.',''))
    assert f(u,10**36)>0>f(u+1,10**36)
    x=u//10**6
    y=10**30
    assert x*10**6>int(base['result']['renewal']['lower'].replace('.',''))+1
    assert x**5>=367*y**5
    assert 10**32*f(x,y)>=70*x**350
    assert (10**32+70)*x**350<=2*10**32*(367*y**5)**70
    print('nested',len(rows),'rows changed cells',len(covered),'labels',len(kinds),'stats',dict(stats),
          'histogram',count,flush=True)
    print('PASS nested',result['lower'],'terms',sum(bool(x) for x in coeff),flush=True)


def reconstruct(sides,switches=(),variants=None,links=(),copies=(),templates=None):
    if switches:
        assert tuple(map(len,[seed['N'],seed['A'],seed['D']]))==(322,19,26)
        cover(seed['N']|seed['A']|seed['D'])
    mass={}
    depth={}
    parity={}
    expands={}
    special={}
    usage=Counter()
    internal_pairs=0
    for c,f in seed.items():
        p=('seed',c)
        mass[p]=len(f)
        depth[p]=1
        parity[p]={'N':0,'A':1,'D':1}.get(c)
        special[p]=('physical',c)
    for key,(J,Q) in sides.items():
        for p,n in [('outside',Q),('inside',J-Q)]:
            assert n>=0
            mass[p,key]=n
            depth[p,key]=int(key.split(',')[0])
            parity[p,key]=None
            special[p,key]=(p,key)
    @lru_cache(maxsize=None)
    def hit(p,q):
        assert depth[p]==depth[q]
        if not mass[p] or not mass[q]: return False
        if p==q: return True
        if {parity[p],parity[q]}=={0,1}: return False
        if p in special or q in special:
            if p[0]=='seed' and q[0]=='seed':
                return bool(occ[p[1]] & occ[q[1]])
            if p[0]=='outside' and parity[q]==0: return False
            if q[0]=='outside' and parity[p]==0: return False
            if {p[0],q[0]}=={'outside','inside'}:
                left,right=(p,q) if p[0]=='outside' else (q,p)
                if left[1]==right[1] or (left[1],right[1]) in links: return False
            return True
        rp,rq=expands[p],expands[q]
        shape_p=tuple(depth[i] for i in rp[0])
        shape_q=tuple(depth[i] for i in rq[0])
        if shape_p!=shape_q: return True
        return any(all(hit(i,j) for i,j in zip(x,y,strict=True)) for x,y in product(rp,rq))
    def merge(state,width,rows):
        nonlocal internal_pairs
        assert state not in mass and width>0
        assert len({tuple(depth[i] for i in r) for r in rows})<=1
        assert all(sum(depth[i] for i in r)==width for r in rows)
        for x,y in combinations(rows,2):
            internal_pairs+=1
            assert not all(hit(i,j) for i,j in zip(x,y,strict=True)),(state,x,y)
        mass[state]=sum(prod(mass[t] for t in r) for r in rows)
        depth[state]=width
        expands[state]=rows
        # Symbolic parity support. Retain a precise parity only if every word
        # is certified to lie in the same pure parity class.
        tags=[tuple(parity[t] for t in r) for r in rows]
        options={None if None in t else sum(t)%2 for t in tags}
        parity[state]=options.pop() if len(options)==1 else None
        return state
    def combine(idx,operands,instructions):
        shape=tuple(depth[o['B']] for o in operands)
        expanded={c:[tuple(op[t] for op,t in zip(operands,s,strict=True)) for s in strings]
                  for c,strings in instructions.items()}
        return expanded,sum(shape)
    def assemble(idx,width,exp):
        return {c:merge((idx,c),width,exp[c]) for c in seed}
    # All raw nodes in the pin are distinct. Use raw addresses and avoid
    # all instruction and union interning.
    layout=read(data/'rectangles.json.gz')
    nodes=layout['nodes']
    assert len(nodes)==len(set(map(tuple,nodes)))
    blocks=[]
    for i,(op,*args) in enumerate(nodes):
        if op=='b':
            book={c:('seed',c) for c in seed}
        elif op=='f':
            switch={'A':'D','D':'A','H':'V','V':'H'}
            book={c:blocks[args[0]][switch.get(c,c)] for c in seed}
        else:
            assert op in ('p','h')
            l,r=args[:2]
            a,b=blocks[l],blocks[r]
            rows,width=combine(i,(a,b),rules['S2a'])
            if op=='h':
                alt=blocks[args[2]]
                for k in 'NAD': rows[k]=[(alt[k],b['N'])]
                for t,(mode,z,y) in enumerate(zip(args[3:],'DA','AD',strict=True)):
                    if mode=='flat':
                        assert parity[a['N']]==0
                        w=str(depth[a['N']])
                        key=','.join([w,str(l),str(r),str(t)])
                        key=key if key in sides else w
                        usage[key]+=1
                        rows['N'].append((('outside',key),b[z]))
                        rows[y].append((('inside',key),b[z]))
                    else:
                        assert mode=='own'
                        rows['N']+= [(a['A'],b[z]),(a['D'],b[z])]
                        rows[y].append((a['N'],b[z]))
            book=assemble(i,width,rows)
        blocks.append(book)
    variants=variants or {}
    # A numerical book can be selected exclusively in a row-specific
    # version, without appearing in the default token substitutions.
    extras={tag for _,_,changes,_ in copies for _,tag in changes if tag is not None}
    assert set(usage)|set(variants)|extras==set(sides)
    assert not set(usage)&(set(variants)|extras)
    reps=[]
    for j,ix in enumerate(layout['representations']):
        if len(ix)==1: reps.append(blocks[ix[0]])
        else:
            assert len(ix)==3
            rows,width=combine(len(nodes)+j,[blocks[x] for x in ix],rules['S3b'])
            reps.append(assemble(len(nodes)+j,width,rows))
    codes=[reps[i][c] for i,c in layout['tokens']]
    # An address descends one row and one position per step. Rebuild
    # signatures separately from the primary verifier. Ordinary polynomials
    # are counted without expanding their words.
    sources=codes.copy()
    if switches or variants or copies:
        swap={}
        for name,items in [(None,switches)]+list(variants.items()):
            assert name is None or (name in sides and len(items)>0)
            for address in items:
                assert len(address)%2 and all(type(z)==int and z>=0 for z in address)
                token,*tail=address
                assert token<len(codes)
                key=tuple(zip(tail[::2],tail[1::2]))
                assert key not in swap.setdefault(token,{})
                swap[token][key]=name
        def replace(p,paths):
            if not paths:
                return p
            if p in special:
                assert set(paths)=={()} and p[0] in ('inside','outside')
                if paths[()] is not None:
                    q=(p[0],paths[()])
                    assert q in mass and depth[q]==depth[p]
                    return q
                t=int(p[0]=='outside')
                k=depth[p]
                name=('plain',k,t)
                if name not in mass:
                    depth[name]=k
                    parity[name]=t
                    special[name]=('plain',t)
                    mass[name]=(367**k+(-1)**t*277**k)//2
                return name
            assert () not in paths
            old=expands[p]
            for path in paths:
                u,v=path[0]
                assert u<len(old) and v<len(old[u])
            rows=[tuple(replace(y,{z[1:]:val for z,val in paths.items() if z[0]==(u,v)})
                        for v,y in enumerate(row)) for u,row in enumerate(old)]
            return merge(('copy',len(mass)),depth[p],rows)
        for token,paths in swap.items():
            codes[token]=replace(codes[token],paths)
    rows=[tuple(start)+tuple(layout['tail_triples'][tail]) for *start,loc in layout['parents']
          for tail in layout['templates'][loc]]
    replacements={}
    for token,column,changes,targets in copies:
        assert type(token) is int and 0<=token<len(sources)
        assert type(column) is int and 0<=column<10 and targets
        table={}
        for address,name in changes:
            assert len(address)%2==0 and all(type(n)==int and n>=0 for n in address)
            assert name is None or (name in sides and ',' in name)
            trail=tuple(zip(address[::2],address[1::2]))
            assert trail not in table
            table[trail]=name
        for row in targets:
            assert type(row) is int and 0<=row<len(rows) and rows[row][column]==token
            assert (row,column) not in replacements
            replacements[row,column]=len(codes)
        codes.append(replace(sources[token],table))
    rows=[tuple(replacements.get((i,j),v) for j,v in enumerate(r)) for i,r in enumerate(rows)]
    shape={tuple(depth[codes[a]] for a in r) for r in rows}
    assert len(shape)==1 and sum(next(iter(shape)))*5==700
    mat=[bytes((depth[x]!=depth[y] or hit(x,y)) for y in codes) for x in codes]
    assert mat==[bytes(r) for r in zip(*mat)]
    hist=inspectpairs(mat,rows)
    print('internal_pairs',internal_pairs,'flat uses',dict(usage),'token rows',len(rows),'shape',shape,
          'terminal first witness histogram',hist,flush=True)
    size=sum(prod(mass[codes[i]] for i in r) for r in rows)
    if templates:
        first,second=templates
        forest_check(read(data/'forest.json'),mass,depth,parity,special,hit,merge)
        nested_check(second,read(data/'interior.json'),mass,depth,parity,special,
                     expands,codes,hit,merge)
        assert first['instructions']['filler175']==second['instructions']['filler175']
        direct=inspect_templates(first,sides,depth,mass,codes,mat)
        assert direct**700>size**350
        inspect_templates(second,sides,depth,mass,codes,mat)
        new=second['result']['renewal']
        num,den=int(new['numerator']),int(new['scale'])
        assert num**350 > direct*den**350
        assert int(first['result']['renewal']['lower'].replace('.',''))+1<num*10**6
    return size


def inspect_templates(obj,sides,depth,mass,codes,mat):
    """Keep the two triples flat. A hole touches every symbol unconditionally."""
    result=obj['result']
    inner=obj['instructions']['filler175']
    outer=obj['instructions']['rows']
    def tag(t,w):
        assert type(t)==int and t>=0 and depth[codes[t]]==w
        return mass[codes[t]]
    def fixed(r):
        return prod(tag(i,w) for i,w in zip(r,(8,16,11),strict=True))
    full=sum(map(fixed,inner))
    first=inspectpairs(mat,inner)
    # Use the verified complete width-eight language, without cutting it.
    assert mat[80][81]==0
    fillers={8:sides['8'][0],16:tag(80,16)+tag(81,16),35:full}
    assert {str(5*w):str(z) for w,z in fillers.items()}==result['fillers']
    # The ordering here makes the extra letter the new, all-touching row.
    wildcard=len(mat)
    relation=[r+bytes([1]) for r in mat]+[bytes([1])*(wildcard+1)]
    counts=Counter()
    encoded=[]
    total=0
    for r in outer:
        assert len(r)==6 and all(type(t)==int and t>=-1 for t in r)
        h=0
        m=1
        w=1
        for triple in [r[:3],r[3:]]:
            if triple==[-1]*3:
                h+=35
                w*=full
            else:
                for a,l in zip(triple,[8,16,11]):
                    if a==-1:
                        h+=l
                        w*=fillers[l]
                    else:
                        m*=tag(a,l)
        counts[h]+=m
        total+=m*w
        encoded.append([wildcard if t==-1 else t for t in r])
    second=inspectpairs(relation,encoded)
    assert result['pairs']==sum(second) and result['filler_pairs']==sum(first)
    assert result['rows']==len(outer) and max(counts)<70
    assert result['dimension']==350 and str(total)==result['M']
    u=int(result['lower'].replace('.',''))
    assert u**350<total*10**12600<(u+1)**350
    info=result['renewal']
    assert {str(5*h):str(m) for h,m in counts.items()}==info['coefficients']
    # Evaluate by Horner's rule in five-letter units.
    def margin(a,b):
        x,y=a**5,b**5
        v=-1
        for i in range(1,71):
            v=v*x+counts[70-i]*y**i
        return v
    z=int(info['lower'].replace('.',''))
    assert margin(z,10**36)>0>margin(z+1,10**36)
    a,b,L,E,d=(int(info[t]) for t in ['numerator','scale','L','blocks','dimension'])
    assert (a,b,L,E,d)==(z//10**6,10**30,10**32,2*10**32,10**33)
    assert L*margin(a,b)>=70*a**350 and a**350>total*b**350
    assert 367*b**5<=a**5 and E*(367*b**5)**70 >= (L+70)*a**350
    print('175 filler and 350 template first witnesses',first,second,flush=True)
    print('exact length 350',total,'bracket',result['lower'],flush=True)
    print('recursive root',info['lower'],'finite comparison at',d,flush=True)
    return total


def check(witness, report, templates=None):
    doc=read(witness)
    sides=side_books(doc)
    assert {k:tuple(v) for k,v in report['side_counts'].items()} == sides
    assert doc.get('switches',[])==report.get('switches',[])
    assert doc.get('variants',{})==report.get('variants',{})
    assert doc.get('links',[])==report.get('links',[])
    copies=doc.get('copies',[])
    assert report.get('copy_summary',[])==[[a,b,len(c),len(d)] for a,b,c,d in copies]
    size=reconstruct(sides,doc.get('switches',[]),doc.get('variants'),ordered_contacts(doc),copies,templates)
    assert int(doc['M']) == size == int(report['M'])
    floor=int(doc['lower'].replace('.',''))
    assert doc['lower']==report['lower'] and len(doc['lower'].split('.')[1])==30
    assert floor**700 < size*10**21000 < (floor+1)**700
    print('verified count and bracket',doc['lower'],size,flush=True)
    return size


if __name__=='__main__':
    ref=read(data/'comparison.json')
    K=int(ref['M'])
    if sys.argv[2:3]==['--witness']:
        if len(sys.argv)!=5:
            raise SystemExit('Expected SCANNER --witness CODE REPORT')
        M=check(Path(sys.argv[3]),read(Path(sys.argv[4])))
    else:
        if len(sys.argv)>3:
            raise SystemExit('Expected SCANNER [CYCLE23]')
        M=check(data/'code.json.gz',read(data/'verified.json'),
                [read(data/name) for name in ('direct.json','templates.json')])
        if len(sys.argv)==3:
            assert check(Path(sys.argv[2]),ref)==K
    if sys.argv[2:3]==['--witness']:
        assert M**10>134753**700
    else:
        first=read(data/'preceding.json')
        du=read(data/'du.json')
        old=read(data/'earlier.json.gz')
        placed=read(data/'placement.json.gz')
        initial=read(data/'initial39.json.gz')
        assert M**700>int(initial['M'])**700>int(placed['M'])**700>int(old['M'])**700
        assert int(old['M'])**700>int(first['M'])**700>int(du['M'])**700>K**700
        assert M**10>134753**700
    print('exact comparisons passed')
