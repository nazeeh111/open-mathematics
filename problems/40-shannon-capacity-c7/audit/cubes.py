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
def inspectpairs(mat,rows):
    n=len(rows)
    w=len(rows[0])
    l=len(mat)
    assert all(len(row)==w for row in rows)
    body=struct.pack('=III',n,w,l)+b''.join(mat)+array('H',chain.from_iterable(rows)).tobytes()
    result=subprocess.run([scanner],input=body,stdout=subprocess.PIPE,check=True)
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
    A={x for x in U if squares[x]&cover(V)}
    D={x for x in U if squares[x]&cover(H)}
    assert A.isdisjoint(D)
    N=U-A-D
    return dict(B=B,N=N,A=A,D=D,O=O,H=H,V=V)
seed=seeds()
occ={k:cover(f) for k,f in seed.items()}
def profile(x):
    return (bool(squares[x]&occ['N']),bool(squares[x]&(occ['A']|occ['D'])))
rules=read(data/'rules.json')
layout=read(data/'rectangles.json.gz')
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
    print('ten',volume,len(ten),len(ten)-inside)
    return len(ten),len(ten)-inside
ten=ten_volume()
def side_books(doc):
    areas=[cover(f) for f in doc['factors']]
    xmat=[bytes(bool(x&y) for y in areas) for x in areas]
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
        hist=inspectpairs(xmat,rows)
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
def reconstruct(sides):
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
        if mass[p]*mass[q]==0: return False
        if p==q: return True
        if p in special or q in special:
            if p[0]=='seed' and q[0]=='seed':
                return bool(occ[p[1]] & occ[q[1]])
            if p[0]=='outside' and parity[q]==0: return False
            if q[0]=='outside' and parity[p]==0: return False
            if p[1]==q[1] and {p[0],q[0]}=={'outside','inside'}: return False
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
    assert usage.keys()==sides.keys()
    reps=[]
    for j,ix in enumerate(layout['representations']):
        if len(ix)==1: reps.append(blocks[ix[0]])
        else:
            assert len(ix)==3
            rows,width=combine(len(nodes)+j,[blocks[x] for x in ix],rules['S3b'])
            reps.append(assemble(len(nodes)+j,width,rows))
    codes=[reps[i][c] for i,c in layout['tokens']]
    rows=[tuple(start)+tuple(layout['tail_triples'][tail]) for *start,loc in layout['parents']
          for tail in layout['templates'][loc]]
    shape={tuple(depth[codes[a]] for a in r) for r in rows}
    assert len(shape)==1 and sum(next(iter(shape)))*5==700
    mat=[bytes((depth[x]!=depth[y] or hit(x,y)) for y in codes) for x in codes]
    assert mat==[bytes(r) for r in zip(*mat)]
    hist=inspectpairs(mat,rows)
    print('internal_pairs',internal_pairs,'flat uses',dict(usage),'token rows',len(rows),'shape',shape,
          'terminal first witness histogram',hist,flush=True)
    return sum(prod(mass[codes[i]] for i in r) for r in rows)
def check(witness, report):
    doc=read(witness)
    sides=side_books(doc)
    assert {k:tuple(v) for k,v in report['side_counts'].items()} == sides
    size=reconstruct(sides)
    assert int(doc['M']) == size == int(report['M'])
    floor=int(doc['lower'].replace('.',''))
    assert doc['lower']==report['lower'] and len(doc['lower'].split('.')[1])==30
    assert floor**700 < size*10**21000 < (floor+1)**700
    print('verified count and bracket',doc['lower'],size,flush=True)
    return size


if __name__=='__main__':
    M=check(data/'code.json.gz',read(data/'verified.json'))
    ref=read(data/'comparison.json')
    K=int(ref['M'])
    if len(sys.argv)>2:
        assert check(Path(sys.argv[2]),ref)==K
    assert M**700 > K**700 and K**10 > 134753**700
    print('exact comparisons passed')
