"""Check one pinned packet stream at a time, against the independent replays."""
import collections
import math
import sys
from pathlib import Path
from array import array

FIVE = '--five' in sys.argv
SIX = '--six' in sys.argv
SPACINGS = range(6,7) if SIX else range(7,21)
CAP = 34 if FIVE else 29 if SIX else 25
SPAN = 33 if FIVE else 27 if SIX else 23

def read(name):
    with open(name, encoding='ascii') as handle:
        for line in handle:
            yield line.split()

def primitive(a,b):
    a=list(a)
    b=list(b)
    while b:
        while len(a)>=len(b):
            offset=len(a)-len(b)
            c=a[-1]*pow(b[-1],-1,5)%5
            for i,r in enumerate(b):
                a[offset+i]=(a[offset+i]-c*r)%5
            while a and a[-1]==0:
                a.pop()
        a,b=b,a
    return len(a)==1

def pack(a):
    # Base 2^16. A site of the sum of two products is at most
    # 2*34*4*4=1088, so digits never carry into another lag.
    bits=array('H',a)
    if sys.byteorder!='little':
        bits.byteswap()
    return int.from_bytes(bits.tobytes(),'little')

def allzero(n):
    bits=array('H')
    bits.frombytes(n.to_bytes(140,'little'))
    if sys.byteorder!='little':
        bits.byteswap()
    return all(r%5==0 for r in bits)

def key(u,v):
    # Group directions provisionally by a short formal-series prefix.
    # Full unwrapped polynomial equality is tested separately, not hashed.
    series=[]
    for k in range(25 if FIVE else 10):
        t=v[k] if k<len(v) else 0
        for j in range(1,min(k+1,len(u))):
            t-=u[j]*series[k-j]
        series.append(t%5)
    return tuple(series)

def row(text):
    a=tuple(map(int,text))
    assert a[0]==1 and a[-1] in (1,4) and set(a)<={0,1,4}
    mask=sum((v!=0)<<k for k,v in enumerate(a))
    neg=sum((v==4)<<k for k,v in enumerate(a))
    return a,mask,neg

def words():
    dirs=collections.defaultdict(list)
    expected=set()
    for p,q in read('directions.txt'):
        u,v=tuple(map(int,p)),tuple(map(int,q))
        assert u[0]==v[0]==1 and len(u)==len(v)<=SPAN
        assert primitive(u,v) and (p,q) not in expected
        dirs[key(u,v)].append((pack(v),pack([(-x)%5 for x in u]),p,q))
        expected.add((p,q))
    witnessed=set()
    local=set()
    counts=collections.Counter()
    for a,b in read('pairs.txt'):
        u,x,m=row(a)
        v,y,n=row(b)
        w=len(a)-1
        assert 7<=w<=SPAN and len(a)==len(b)
        assert u[-1]==1 and v[-1]==4 and x.bit_count()+y.bit_count()==15
        record=(w,15,x,y,m,n)
        assert record not in local
        local.add(record)
        counts[w]+=1
        A,B=pack(u),pack(v)
        assert allzero(A*pack(u[::-1])+B*pack(v[::-1]))
        matches=[(p,q) for Q,mP,p,q in dirs[key(u,v)] if allzero(A*Q+B*mP)]
        assert len(matches)==1
        p,q=matches[0]
        witnessed.update(((p,q),(q,p)))
    assert witnessed==expected
    seen=set()
    groups=[]
    indexed=0
    for line in sys.stdin:
        tag,*parts=line.split()
        record=tuple(map(int,parts))
        assert record[0]==7+len(groups)
        if tag=='pair':
            assert record not in seen
            seen.add(record)
            indexed+=1
        else:
            assert tag=='group'
            d,nodes,leaves,accepted=record
            assert indexed==accepted==counts[d] and nodes>0 and leaves>=accepted
            print('span',d,'equal',accepted)
            groups.append(d)
            indexed=0
    assert indexed==0 and groups==list(range(7,SPAN+1))
    assert local==seen
    print('exact signed set',len(local),'directions',len(expected),'all norms and determinants verified')

def graph():
    eligible=collections.Counter()
    starts=collections.Counter()
    tested={}
    for v in read('paths.log'):
        if v[0]=='width':
            i,a,b=map(int,v[1:])
            eligible[i]=a
            starts[i]=b
        if v[0].isdigit():
            h,shifts,cases,possible,visits,hits=map(int,v)
            assert not hits
            tested[h]=(shifts,cases,possible)
        assert v[0]!='PATH'
    assert set(eligible)==set(starts)==set(range(1,CAP+1))
    assert set(tested)==set(SPACINGS)
    books={}
    hist=collections.Counter()
    lows=collections.Counter()
    retained_hits=0
    for p,q,status,*fields in read('catalog.txt'):
        assert (p,q) not in books
        books[p,q]=status
        if status=='pass':
            hist[len(p)-1]+=1
            retained_hits+=int(fields[0])
        else:
            assert status=='low'
            lows[int(fields[0])]+=1
    assert set(books)=={tuple(x) for x in read('directions.txt')}
    assert sum(eligible.values())==sum(hist.values())
    verified={}
    for p,q,a,b,weight in read('witness.txt'):
        u,v=tuple(map(int,a)),tuple(map(int,b))
        assert (p,q) not in verified and 1<=len(a)==len(b)<=CAP
        w=sum(min(t,5-t)**2 for t in u+v)
        assert 0<w==int(weight)<15
        assert allzero(pack(u)*pack(map(int,q))+pack(v)*pack([(-int(t))%5 for t in p]))
        verified[p,q]=w
    assert set(verified)=={k for k,v in books.items() if v=='low'}
    print('sparse low-witness set equal',len(verified))
    seen=set()
    expected={(h,s) for h in SPACINGS for s in range(1,86) if math.gcd(h,s)<=2}
    degrees={}
    counts=collections.Counter()
    ratios=collections.Counter()
    nstarts=collections.Counter()
    found_end=False
    for line in sys.stdin:
        tag,*data=line.split()
        assert not found_end
        if tag=='degree':
            d,n=map(int,data)
            assert d not in degrees
            degrees[d]=n
        elif tag=='case':
            h,s,r,b,calls,hits=map(int,data)
            assert (h,s) in expected and (h,s) not in seen
            seen.add((h,s))
            lim=(170-s+h-1)//h
            assert r==sum(eligible[w] for w in range(1,lim+1))
            assert b==sum(starts[w] for w in range(1,lim+1))
            assert calls>=b and hits==0
            counts[h]+=1
            ratios[h]+=r
            nstarts[h]+=b
        else:
            assert tag=='end'
            njobs,ndirs,nsmall,calls,tests,hits=map(int,data)
            assert njobs==len(expected) and ndirs==len(books) and nsmall==sum(lows.values())
            prior,=read('prior.log')
            ledger={k:int(v) for k,v in zip(prior[::2],prior[1::2])}
            assert ledger['directions']==ndirs and ledger['discarded']==nsmall
            assert ledger['retained_completions']==retained_hits
            assert retained_hits+ledger['earlier_completions']==ledger['aggregate']==hits
            print('production completion count',hits,'retained completions',retained_hits,'difference',hits-retained_hits)
            found_end=True
    assert dict(hist)==degrees and seen==expected and found_end
    for h in SPACINGS:
        assert tested[h]==(counts[h],counts[h]*sum(hist.values()),ratios[h])
        print('h',h,'cases',counts[h],'ratios',ratios[h],'starts',nstarts[h])
    print('graph matched',len(seen),'cases',sum(ratios.values()),'eligible',sum(nstarts.values()),'starts')
    print('retained',sum(hist.values()),'low witnesses',dict(lows))

if __name__=='__main__':
    assert __debug__
    assert sys.argv[2:] in ([],['--six'],['--five'])
    if FIVE:
        assert sys.argv[1]=='pairs'
    {'pairs':words,'graph':graph}[sys.argv[1]]()
