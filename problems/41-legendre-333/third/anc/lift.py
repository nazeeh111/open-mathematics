"""Actual sign lifts. Use integer lag counts on 333 bits throughout."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

HERE=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("Enable assertions.")
ALL=(1<<333)-1
INDEX=range(333)
def words():
    a,b,c,d=(tuple(2*int(j)-3 for j in line)
             for line in (HERE/'pairs.txt').read_text().splitlines())
    return [(a,b),(c,d)]

def subtract(x,y):
    return [(a-b)%3 for a,b in zip(x,y)]

def linear(f,n):
    """Solve f(x)=0 over F3, given an affine function, including its constant."""
    y=f([0]*n)
    cols=[subtract(f([int(k==j) for k in range(n)]),y) for j in range(n)]
    a=[list(r)for r in zip(*cols,y)]
    raw=[r[:n]for r in a]
    piv=[];free=[]
    for j in reversed(range(n)):
        i=len(piv)
        h=next((k for k in range(i,len(a)) if a[k][j]),None)
        if h is None:
            free.append(j)
            continue
        a[i],a[h]=a[h],a[i]
        z=a[i]=[t*a[i][j]%3 for t in a[i]]
        for k,t in enumerate(a):
            if k!=i and t[j]:
                a[k]=[(v-t[j]*w)%3 for v,w in zip(t,z)]
        piv.append(j)
    if any(row[n]for row in a[len(piv):]):return None
    v=[0]*n
    for i,j in enumerate(piv):v[j]=-a[i][-1]%3
    assert not any(f(v))
    ker=[]
    for k in free:
        r=[0]*n
        r[k]=1
        for i,j in enumerate(piv):r[j]=-a[i][k]%3
        ker.append(r)
    return v,ker,[r[:n]for r in a[:len(piv)]],raw

def value(x,basis,digits):
    assert len(digits)==len(basis)
    v=x[:]
    for h,row in zip(digits,basis):
        if h:v=[(a+h*b)%3 for a,b in zip(v,row)]
    return v

def quadratic(f,n):
    """Interpolate constant, linear and homogeneous terms by finite differences."""
    def unit(i):return [int(i==j)for j in range(n)]
    c=f([0]*n)
    y=[subtract(f(unit(j)),c)for j in range(n)]
    z=[subtract(f([2*k for k in unit(j)]),c)for j in range(n)]
    l=[subtract(z[j],y[j])for j in range(n)]
    diag=[subtract(y[j],l[j])for j in range(n)]
    q=[]
    for i in range(n):
        for j in range(i):
            w=[a+b for a,b in zip(unit(i),unit(j))]
            q.append(subtract(subtract(subtract(f(w),c),y[i]),y[j]))
        q.append(diag[i])
    words=[n,len(c),*c,*(s for r in l+q for s in r)]
    return (' '.join(map(str,words))+' end\n').encode()

def lag(v,s):
    s%=333
    return 333-2*(v^(((v<<s)&ALL)|(v>>(333-s)))).bit_count()

def decode(v):
    return [1-2*((v>>j)&1)for j in INDEX]

def residues(P,shifts):
    a,b=P
    return [((lag(a,j)+lag(b,j)+2)//4)%3 for j in shifts]

def certify(P,pair):
    words=[decode(v)for v in P]
    for w,x in zip(words,pair):
        assert sum(w)==1 and all(sum(w[j::111])==x[j] for j in range(111))
    assert words[0][0]==1 and all(words[0][j]==-words[0][-j] for j in range(1,333))
    a,b=P
    errors=[]
    for s in INDEX:
        v=lag(a,s)+lag(b,s)+2-668*(s==0)
        assert v%12==0
        if v:errors.append((s,v))
    if not errors:
        assert all(sum(w[i]*w[i-s] for w in words for i in INDEX)==668*(s==0)-2 for s in INDEX)
        print("SIGN SOLUTION",words,flush=True)
    return errors

def orbit(i):
    return [i,10*i%111,100*i%111]

def lag_classes():
    # Use the largest available index in each lag class up to sign and ten.
    elements=set(range(1,111));ans=[]
    while elements:
        i=max(elements)
        ans.append(i)
        elements.difference_update(orbit(i)+orbit(111-i))
    assert len(ans)==19
    return ans
SHIFTS=lag_classes()
NEXT=[s+111 for s in SHIFTS]
ROT=[10*s%333 for s in SHIFTS]

def put(P,i,e):
    # Bits at the three indices above i, using depth relative to -1,0,1.
    b=0
    for j in range(i,333,111):
        d=(j-((i+1)%3-1))//3%3
        x=P[i]
        y=x//3 if abs(x)==3 else -x if d==e else x
        if y<0:b|=1<<j
    return b

class Problem:
    def __init__(self,pair):
        A,B=pair
        self.pair=pair
        for v in pair:
            assert len(v)==111 and all(abs(x)in (1,3)for x in v) and sum(v)==1
            assert all(v[i]==v[10*i%111] for i in range(111))
        assert A[0]==1 and all(A[i]==-A[-i] for i in range(1,111))
        assert A[37]==-1 and [B[j]for j in (0,37,74)]==[3,-1,-1]
        assert all(sum(w[j]*w[j-s]for j in range(111)for w in pair)==668*(s==0)-6 for s in range(111))
        self.tables=[]
        self.fixed=[]
        for u,P in enumerate(pair):
            # The central B depths at 37 and 74 are normalized to zero.
            fixed=sum(put(P,i,0)for i in range(111) if abs(P[i])==3 or (u==1 and i%37==0))
            self.fixed.append(fixed)
            free={i for i in range(111)if i%37 and abs(P[i])==1}
            while free:
                J=orbit(max(free))
                assert set(J)<=free
                free.difference_update(J)
                if u==0:
                    assert {111-j for j in J}<=free
                    free.difference_update(111-j for j in J)
                def part(j,d):
                    return put(P,j,d)+(0 if u else put(P,111-j,-d%3))
                choices=[sum(part(j,(c+h*p)%3)for h,j in enumerate(J))
                         for p in range(3)for c in range(3)]
                self.tables.append((u,choices))
            if not u:self.n=len(self.tables)
        self.m=len(self.tables)
        self.center=[put(A,0,d) for d in range(3)]
        self.other=[put(A,37,d)+put(A,74,-d%3) for d in range(3)]

    def signs(self,p,c,t):
        assert len(p)==self.m and len(c)==self.m+1 and abs(t)==1
        v=self.fixed[:]
        v[0]|=self.center[t%3]|self.other[c[-1]]
        for j,(u,table) in enumerate(self.tables):
            v[u]|=table[3*p[j]+c[j]]
        return v

def polynomials(P):
    m=P.m
    zero=[0]*m
    def L(signs):return subtract(residues(signs,NEXT),residues(signs,SHIFTS))
    def C(x):return P.signs(zero,x+[0],-1)
    z=L(C(zero))
    base,ker,s,raw=linear(lambda x:subtract(L(C(x)),z),m)
    assert not any(base) and len(s)==18
    assert len(linear(lambda x:subtract(L(C(x+[0]*(m-P.n))),z),P.n)[1])==0
    assert len(linear(lambda x:subtract(L(C([0]*P.n+x)),z),m-P.n)[2])==18
    b=residues(C(zero),SHIFTS)
    def homog(v):
        p=value(base,ker,v)
        u=residues(C(p),SHIFTS)
        w=residues(C([-x%3 for x in p]),SHIFTS)
        return [(-t-a-d)%3 for t,a,d in zip(b,u,w)]
    yield 'slopes',len(ker),quadratic(homog,len(ker)),base,ker,s
    for t in (-1,1):
        x,k,a,_=linear(lambda y:L(P.signs(zero,y,t)),m+1)
        assert len(a)==19 and len(k)==len(ker)
        def q(d):return residues(P.signs(zero,value(x,k,d),t),SHIFTS)
        data=quadratic(q,len(k))
        # At the central lag 74, all noncentral contributions occur three times.
        # Reject a nonzero constant equation before any enumeration.
        i=SHIFTS.index(74)
        eq=list(map(int,data.split()[2:-1]))[i::19]
        assert not any(eq[1:])
        if eq[0]:
            print('Central obstruction',t,eq[0],flush=True)
            continue
        yield 'fixed',len(k),data,x,k,t

def choices(P,p,t):
    def moments(c):
        v=P.signs(p,c,t)
        b=residues(v,SHIFTS)
        return subtract(residues(v,NEXT),b)+subtract(residues(v,ROT),b)
    r=linear(moments,P.m+1)
    if r is None:return
    x,k,_,_=r
    yield len(k)
    for d in product(range(3),repeat=len(k)):
        c=value(x,k,d)
        v=P.signs(p,c,t)
        if not any(residues(v,SHIFTS)):
            assert not any(moments(c))
            yield v

def compile_one(root,name):
    f=HERE/(name+'.cpp')
    exe=root/name
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',f,'-o',exe],check=True)
    return exe

def scan(root,data,n,cache,workers):
    exe=root/'ternary'
    stamp=sha256((HERE/'ternary.cpp').read_bytes()+data).hexdigest()
    stop=3**max(0,n-11)
    def part(start):
        end=min(stop,start+4096)
        f=cache/(stamp+'.'+str(start)+'.txt')if cache else None
        if f and f.exists():
            h,b=f.read_bytes().split(b'\n',1)
            assert h.decode()==sha256(str((stamp,start)).encode()+b).hexdigest()
        else:
            b=subprocess.check_output([exe,str(start),str(end)],input=data)
            if f:
                tmp=f.with_suffix('.new')
                tmp.write_bytes(sha256(str((stamp,start)).encode()+b).hexdigest().encode()+b'\n'+b)
                tmp.replace(f)
        *rows,last=b.decode().splitlines()
        assert last=='done %d %d %d %d'%(start,end,len(rows),(end-start)*3**min(11,n))
        assert len(rows)==len(set(rows))
        for s in rows:
            assert set(s)<=set('012') and len(s)==n and start<=int(s[11:][::-1]or '0',3)<end
        return [list(map(int,s))for s in rows]
    found=[]
    with ThreadPoolExecutor(max_workers=workers)as pool:
        for rows in pool.map(part,range(0,stop,4096)):found.extend(rows)
    return found

def distribution(P,independent,root,cache):
    m,n=P.m,P.n
    d=len(independent)
    raw=('%d %d %d\n'%(n,m,d)+'\n'.join(' '.join(map(str,r))for r in independent)+'\n').encode()
    key=sha256((HERE/'weights.cpp').read_bytes()+raw).hexdigest()
    f=cache/(key+'.weight')if cache else None
    if f and f.exists():
        h,b=f.read_bytes().split(b'\n',1)
        assert h.decode()==sha256(raw+b).hexdigest()
    else:
        b=subprocess.check_output([root/'weights'],input=raw)
        if f:
            tmp=f.with_suffix('.new')
            tmp.write_bytes(sha256(raw+b).hexdigest().encode()+b'\n'+b)
            tmp.replace(f)
    data=[list(map(int,r.split()))for r in b.splitlines()]
    assert sum(k for i,j,k in data)==3**d and data[0]==[0,0,1]
    def coeff(h):
        return [[sum((-1)**k*comb(i,k)*2**(j-k)*comb(h-i,j-k)for k in range(j+1))
                for j in range(h+1)]for i in range(h+1)]
    X,Y=coeff(n),coeff(m-n)
    spec={}
    for a in range(n+1):
        for b in range(m-n+1):
            v=sum(k*X[i][a]*Y[j][b] for i,j,k in data)
            assert v>=0 and v%3**d==0
            if v:spec[a,b]=v//3**d
    assert spec[0,0]==1 and sum(spec.values())==3**(m-d)
    del spec[0,0]
    assert all(b for a,b in spec)
    for tag,g in [('single',lambda a,b:a+b),('paired',lambda a,b:2*a+b),
                  ('second',lambda a,b:b),('only second',lambda a,b:b if not a else 100)]:
        l=min(g(a,b)for a,b in spec)
        print(tag,l,[(a,b,c)for (a,b),c in spec.items()if g(a,b)==l],flush=True)
    return spec

def verify(P,root,cache,nw):
    stats=Counter()
    for kind,n,data,v,k,extra in polynomials(P):
        print(kind,P.m,n,flush=True)
        if kind=='slopes':distribution(P,extra,root,cache)
        found=scan(root,data,n,cache,nw)
        print(kind,'roots',len(found),flush=True)
        if kind=='slopes':
            assert [0]*n in found
            for d in found:
                if not any(d):continue
                p=value(v,k,d)
                for sign in (-1,1):
                    for j,b in enumerate(choices(P,p,sign)):
                        if j==0:
                            stats['free '+str(b)]+=1
                            stats['assignments']+=3**b
                        else:
                            err=certify(b,P.pair)
                            stats['nonconstant']+=1
                            assert err
            print('slopes',stats,flush=True)
        else:
            for d in found:
                c=value(v,k,d)
                b=P.signs([0]*P.m,c,extra)
                errors=certify(b,P.pair)
                assert errors and all(a%12==0 for _,a in errors)
                stats['constant']+=1
                stats['first '+str(errors[0][0])]+=1
                if all(j%3 and j%37 for j,_ in errors):stats['only units']+=1
    print('result',P.m,stats,flush=True)
    return stats

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cache',type=Path)
    ap.add_argument('--workers',type=int,default=1)
    args=ap.parse_args()
    if args.cache:args.cache.mkdir(exist_ok=True,parents=True)
    assert args.workers>0
    with TemporaryDirectory() as u:
        root=Path(u)
        for name in ('ternary','weights'):compile_one(root,name)
        for pair in words():verify(Problem(pair),root,args.cache,args.workers)
if __name__=='__main__':main()
