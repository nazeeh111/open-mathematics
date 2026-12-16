"""Three independent trace colorings on the unit circle, arbitrary partner."""
from collections import defaultdict
from hashlib import sha256
from itertools import product
import json
from math import prod,gcd
import circle as t
import four_swaps as sw
from quartic import prime
if not __debug__:
    raise SystemExit('Disable Python optimization.')

BOOK='6b0cf823e9ac9ed727dde2ae29f9417ce838e89cefcaaf50d9d743714170fd49'


def read():
    b=(t.E/'trace-colors.json').read_bytes()
    assert sha256(b).hexdigest()==BOOK
    return json.loads(b)


def tr(v):
    a,b,c=t.rep(v)
    return (3*a-2*c)%11
def layers():
    p=t.points();assert p[1]==(665,694)
    for u,v in p:
        for x in u,v:
            a=x
            for _ in range(10):a=t.mul(a,x)
            b=a
            for _ in range(10):b=t.mul(b,a)
            assert t.plus(t.plus(x,a),b)==tr(x)
    pr=t.profiles()[1]
    P=sorted(set((a,b,c,d,e)for a,b,c,d,e,k in pr if k==0 and d<=e))
    U=sorted({(a,b,c)for a,b,c,d,e in P})
    I=t.orbit();sets=[]
    for l in range(3):
        rr=[i for i in I if i%3==l]
        assert len(rr)==len(set(rr))==36+(l>0)
        opts=defaultdict(set)
        for a,b in [(1,d)for d in range(11)]+[(0,1)]:
            v=[(a*tr(p[i][0])+b*tr(p[i][1]))%11 for i in rr]
            cells=[[i for i in range(len(rr))if v[i]==j]for j in set(v)]
            for mask in range(1<<len(cells)):
                ids=[k for j,c in enumerate(cells)if mask>>j&1 for k in c]
                if l==0:
                    row=[rr[j]%9 for j in ids]
                    key=tuple(row.count(r)for r in (0,3,6))
                    if key not in U:continue
                else:
                    key=len(ids)
                    if key not in {r[2+l]for r in P}:continue
                word=sum(1<<j for j in ids)
                opts[key].add(word)
        if l==1:
            for key,vs in opts.items():
                sub=set()
                perm=[rr.index(t.norm((r+111)%333)) for r in rr]
                def rotate(n):return sum(((n>>i)&1)<<j for i,j in enumerate(perm))
                for n in vs:
                    v=rotate(n);u=rotate(v)
                    assert v in vs and u in vs and rotate(u)==n
                    sub.add(min(n,v,u))
                opts[key]=sub
        sets.append([rr,opts])
    def cs(X):
        return [sets[i][1][k] for i,k in enumerate((X[:3],X[3],X[4]))]
    n=0;sizes=[];lines=[(t.E/'cosines.txt').read_text().strip()]
    for rr,opts in sets:lines.append(' '.join(map(str,rr)))
    lines.append(str(len(P)))
    for j,X in enumerate(P):
        a,b,c=cs(X);volume=len(a)*len(b)*len(c);n+=volume;sizes.append(volume)
        lines.extend(' '.join(map(str,[len(v),*sorted(v)]))for v in (a,b,c))
    assert len(P)==28 and n==126453696
    return P,sizes,sets,('\n'.join(lines)+'\n').encode()

def word(s):
    assert len(s)==333 and set(s)=={'+','-'}
    a=[1 if v=='+'else -1 for v in s]
    assert sum(a)==1 and a[::111]==[-1,1,1] and all(a[121*i%333]==a[i]for i in range(333))
    return a


def test_list(book):
    P,sizes,sets,b=layers()
    assert sha256(b).hexdigest()==book['source']
    assert len(book['jobs'])==len(P)
    rows=[]
    for i,(X,vol,(hits,counts)) in enumerate(zip(P,sizes,book['jobs'])):
        assert len(counts)==5 and counts[0]==vol and counts[-1]==len(hits)
        assert all(u>=v for u,v in zip(counts,counts[1:]))
        for s in hits:
            a=word(s)
            for k,(I,L) in enumerate(sets):
                d=X[:3] if not k else X[2+k]
                assert sum((a[h]<0)<<j for j,h in enumerate(I))in L[d]
            rows.append(s)
    assert sorted(set(rows))==sorted(book['order']) and len(set(rows))==len(rows)==15
    return b


def margins(a,record):
    assert t.project(a,3)==[13,3,-15]
    f,g=record['factors']
    for n,fac in ((37,f),(111,g)):
        for p in fac:
            prime(p)
            assert gcd(p,n)==1
            if n==111:assert 10 in {pow(p,k,111)for k in range(36)}
        assert prod(fac)==t.realnorm(a,n)
    assert len(set(f))==len(f)
    assert len([p for p in f if p%37!=1])==1
    assert all(pow(p,3,37)==1 for p in f)
    x=t.project(a,37)
    coeff=[167*(i==0)-v for i,v in enumerate(t.corr([(1-h)//2 for h in x]))]
    symbols=[]
    for p in f:
        if p%37!=1:continue
        r=next(v for u in range(2,p)if (v:=pow(u,(p-1)//37,p))!=1)
        roots=[u for i in range(1,19) if sw.apply(coeff,(u:=pow(r,i,p)),p)==0]
        assert len(roots)==3
        symbols.extend(sw.symbol(p,h)for h in roots)
    assert symbols==record['symbols']
    num=sum(sum(x*y for x,y in zip(s,symbols))%37==0 for s in product((-1,1),repeat=len(symbols)))
    ys=record['margins']
    assert len(set(map(tuple,ys)))==len(ys)==2*num
    out=[]
    for row in ys:
        assert len(row)==13 and all(type(v)is int and v%2 for v in row)
        y=[row[0]]*37
        for i in range(36):y[pow(2,i,37)]=row[1+i%12]
        assert sum(y)==1 and sum(i*v for i,v in enumerate(y))%37==0
        assert all(u+v==668*(i==0)-18 for i,(u,v)in enumerate(zip(t.corr(x),t.corr(y))))
        if max(map(abs,y))<=9:
            assert len({v%3 for v in y})>1
            out.append(y)
    return sorted(out)


def verify():
    book=read()
    test_list(book)
    counts=defaultdict(int)
    for k,s in enumerate(book['order']):
        a=word(s)
        rec=book['cases'][k]
        if 'prime' in rec:
            n,p=rec['length'],rec['prime']
            prime(p)
            assert n in (111,333)and gcd(p,n)==1
            assert pow(p,3,n)==n-1 or p%n==n-1
            assert t.valuation(t.realnorm(a,n),p)==rec['exponent'] and rec['exponent']%2
            counts[n]+=1
        else:
            ys=margins(a,rec)
            assert len(ys)==(2 if k==4 else 8)
            assert len(rec['output'].splitlines())==len(ys)
            for i,line in enumerate(rec['output'].splitlines()):
                q,j,n,r,l,v,rows,cols,good,tot,mod,exact=line.split()
                assert q=='tested' and int(j)==i and int(n)==(8 if k==4 else 6)
                assert (int(r),int(l),int(v),int(rows),int(mod),int(exact))==(6,7,729,177147,0,0)
            counts[37]+=len(ys)
    assert counts=={111:11,333:2,37:10}
    print('Trace colors, 126453696 words, 15 spectral survivors, 13 norm failures, 10 terminal margins')


def alternate(cache):
    # Frobenius orbits give the traces without using a trace formula.
    P=t.points()
    def tr3(i,k):
        x=t.plus(P[i][k],t.plus(P[121*i%333][k],P[322*i%333][k]))
        assert 0<=x<11
        return x
    src=[(t.E/'cosines.txt').read_text().strip()]
    src+=[' '.join(str(tr3(j,k))for k in range(2))for j in range(333)]
    src+=[' '.join(map(str,p))for p in sorted(t.profiles()[0])]
    w=cache.folder/'trace-layers.in'
    w.write_text('\n'.join(src)+'\n')
    out='\n'.join(['126453696',*sorted(read()['order'])])+'\n'
    cache.job('trace-layers',[cache.compile('check_trace_colors')],stdin=w,out=out.encode())


def replay(cache):
    alternate(cache)
    book=read()
    data=cache.folder/'trace-colors.in'
    data.write_bytes(test_list(book))
    for j,(hits,counts)in enumerate(book['jobs']):
        cache.job('trace-colors-'+str(j),[cache.compile('linear_trace'),j],stdin=data,
                  out=''.join(s+'\n'for s in hits).encode(),
                  err=(' '.join(map(str,counts))+' \n').encode())
    for j in (4,5):
        a=word(book['order'][j])
        rec=book['cases'][j]
        w=cache.folder/f'trace-partner-{j}.in'
        w.write_bytes(t.partner_input(t.project(a,111),margins(a,rec),[(-5,3,3)]))
        cache.job('trace-partner-'+str(j),[cache.compile('circle_partner')],stdin=w,
                  out=rec['output'].encode())


if __name__=='__main__':verify()
