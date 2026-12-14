"""Exhaustive tests independent of the proof. Run from this directory with python3 -B finite.py."""
from audit import *
from itertools import combinations

def tilings(maxn=30,depth=10):
    num=Counter()
    for n in range(2,maxn+1,2):
        for suffix in product('10',repeat=n//2-1):
            half='1'+''.join(suffix)
            w=half+''.join('1' if t=='0' else '0' for t in half[::-1])
            kind,r=classify(w)
            d=int(w[::-1],2)
            rev=int(w,2)>>r
            # Enumerate all possible first complete subintervals without presupposing blocks.
            found=set()
            def extend(bits,path):
                if bits and (bits & (bits+1))==0:
                    found.add(path)
                    return
                if len(path)==depth:
                    num['open prefixes']+=1
                    return
                i=(bits^(bits+1)).bit_length()-1
                for tag,a in zip('DR',(d,rev)):
                    cover=a<<i
                    if not bits&cover: extend(bits|cover,path+((i,tag),))
            extend(0,())
            if kind=='interval': expected={((0,l),) for l in 'DR'}
            elif kind=='regular': expected={((0,l),(r,h)) for l,h in product('DR',repeat=2)}
            else:
                expected={((0,'D'),(r,'R'))}
                if kind=='special':
                    expected.add(((0,'R'),(2*r,'R'),(n-r,'D'),(n+r,'D')))
            assert found==expected,(n,w,found,expected)
            num[kind]+=1
    print('mirror masks',dict(num),flush=True)

def compare_modular(maxn=14):
    for n in range(1,maxn+1):
        byres=defaultdict(list)
        for x in words(n): byres[tuple(v%n for v in lags(x))].append(x)
        actual={(x,y) for sig,xx in byres.items() for x in xx for y in byres.get(tuple(-a%n for a in sig),())}
        exact={p for p in actual if golay(*p)}
        assert exact==set(pairs(n))
        expected=set(exact)
        for d in range(1,n//2+1):
            if n%(2*d): continue
            m=n//2
            sites=[2*d*(a//d)+a%d for a in range(m)]
            for x,y in product(words(m),repeat=2):
                p=[0]*n
                q=[0]*n
                for i,a in enumerate(sites): p[a]=x[i];q[a]=y[i]
                if not golay(p,q): continue
                assert golay(x,y)
                for ep in signs:
                    a=tuple(p[i]+(ep*p[i-d] if i>=d else 0) for i in range(n))
                    b=tuple(q[i]+(ep*q[i-d] if i>=d else 0) for i in range(n))
                    assert add(lags(a),lags(b))==tuple(ep*n if i==d else 0 for i in range(1,n))
                    expected.add((a,b))
        assert expected==actual
        if n%4==2 and n>2: assert actual==exact
        print('lag-modular n exact other',n,len(exact),len(actual-exact),flush=True)
    n,d=20,2
    for x,y in pairs(10):
        p,q=([z[2*(i//4)+i%4] if i%4<2 else 0 for i in range(n)] for z in (x,y))
        if not golay(p,q):
            print('packed alone insufficient',x,y,add(lags(p),lags(q)),flush=True)
            return
    raise AssertionError('expected an example of packing asymmetry')

@cache
def arrays(k):
    # Pair individual 2-by-k arrays by their vector of literal two-dimensional lag sums.
    dic=defaultdict(list)
    for x,y in product(words(k),repeat=2):
        corr=add(lags(x),lags(y))+tuple(sum(x[i]*y[i+d] for i in range(k) if 0<=i+d<k) for d in range(1-k,k))
        dic[corr].append((x,y))
    return tuple((x,y,z,w) for h,ll in dic.items() for x,y in ll for z,w in dic.get(scale(h,-1),()))

def audit_mixtures(maxk=8):
    # Direct combined Laurent norms. Cell scale q=6 represents all q>=6 because differences
    # are q*j+e, |e|<=2. A translated term at -1 can be handled without Laurent arithmetic.
    q=6
    for k in range(1,maxk+1):
        attempts=Counter()
        wins=Counter()
        def evaluate(e,f,kind):
            positions=[]
            for seq in (e,f):
                positions.append(tuple((b-a,i,j) for j,b in enumerate(seq) for i,a in enumerate(seq[:j])))
            # Build the exact lag equations, including contributions across all cell boundaries.
            eqs=defaultdict(list)
            for u,table in enumerate(positions):
                for d,i,j in table:
                    assert d>0
                    eqs[d].append((1<<(i+u*k))|(1<<(j+u*k)))
            attempts[kind]+=4**k
            if any(len(eq)%2 for eq in eqs.values()): return
            tests=sorted(eqs.values(),key=len)
            # Fix one sign per row. Both signs can be restored independently.
            for bits in range(4**(k-1)):
                code=(bits&((1<<(k-1))-1))|((bits>>(k-1))<<k)
                if all(sum((code&m).bit_count()==1 for m in eq)*2==len(eq) for eq in tests):
                    wins[kind]+=4
        def place(i,e,f,a,b):
            if i==k:
                evaluate(e,f,'mixed' if a*b else ('ordinary' if a else 'alternative'))
                return
            place(i+1,e+[q*i],f+[q*i],a+1,b)
            if i+1<k:
                place(i+2,e+[q*(i+1)-1,q*(i+1)+1],f+[q*i-1,q*i+1],a,b+1)
        place(0,[],[],0,0)
        assert wins['mixed']==0 and wins['ordinary']==len(pairs(k))
        assert wins['alternative']==(len(arrays(k//2)) if not k%2 else 0)
        print('blocks k mixed candidates wins',k,attempts['mixed'],dict(wins),flush=True)

def det_search(x,y,limit,mod):
    # One coefficient at a time using only the determinant condition. No gap or mask pruning.
    n=len(x)
    out=defaultdict(set)
    def grow(a,b):
        i=len(a)
        if i:
            for j in range(i,i+n-1):
                if sum(x[t]*b[j-t]-y[t]*a[j-t] for t in range(j-i+1,min(j+1,n)))%mod: break
            else: out[i].add((a,b))
        if i==limit: return
        u=sum(x[t]*b[i-t]-y[t]*a[i-t] for t in range(1,min(n,i+1)))
        for c,d in product(signs,repeat=2):
            if (u+x[0]*d-y[0]*c)%mod==0: grow(a+(c,),b+(d,))
    grow((),())
    return out

def predicted(x,y,limit):
    w=mask(x,y); kind,r=classify(w); n=len(x); m=n//2
    u=tuple((a,b) if t=='1' else (0,0) for a,b,t in zip(x,y,w))[:n-r]
    v=tuple((-b,a) for a,b in u[::-1])
    def make(width,places):
        for sig in words(len(places)):
            a=[0]*width;b=[0]*width
            for s,(j,obj) in zip(sig,places):
                for i,(c,d) in enumerate(obj,j): a[i]+=s*c;b[i]+=s*d
            assert set(a+b)<={1,-1}
            yield tuple(a),tuple(b)
    if kind=='interval':
        blocks=[p for obj in (u,v) for p in make(m,[(0,obj)])]
    elif kind=='regular':
        blocks=[p for h,l in product((u,v),repeat=2) for p in make(n,[(0,h),(r,l)])]
    else:
        blocks=list(make(n,[(0,u),(r,v)]))
        if kind=='special': blocks+=list(make(2*n,[(0,v),(2*r,v),(n-r,u),(n+r,u)]))
    out=defaultdict(set)
    def append(a,b):
        for p,q in blocks:
            z=(a+p,b+q); length=len(z[0])
            if length>limit: continue
            assert z not in out[length]
            out[length].add(z); append(*z)
    append((),())
    return out

def audit_determinants():
    for n in (2,4,8,10,16,20):
        samples=pairs(n)
        if n>10: samples=tuple({mask(*p):p for p in samples}.values())
        count=0; long=set()
        for x,y in samples:
            category,r=classify(mask(x,y))
            limit=6 if n==2 else 2*n+2
            if (category,r) not in long:
                limit=8 if n==2 else (4*n if n<=10 else 3*n)
                long.add((category,r))
            actual=det_search(x,y,limit,n)
            assert actual==predicted(x,y,limit)
            if n%4==2 and n>2: assert actual==det_search(x,y,limit,n//2)
            count+=sum(map(len,actual.values()))
            for length,allsol in actual.items():
                k=length//n
                if category=='interval': expected=len(pairs(length//(n//2)))
                elif category=='regular': expected=len(arrays(k))
                elif category=='ordinary': expected=len(pairs(k))
                else: expected=len(pairs(k))+(len(arrays(k//2)) if not k%2 else 0)
                assert sum(golay(*p) for p in allsol)==expected
        print('det n inputs accepted (input,output)',n,len(samples),count,flush=True)

if __name__=='__main__':
    tilings()
    compare_modular()
    audit_mixtures()
    audit_determinants()
