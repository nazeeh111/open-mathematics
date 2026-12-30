"""A second construction of the equations, using the inverse generator and
integer sign correlations. Scalar coordinates here use row residues 0,1,2.
"""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,subprocess
import lift
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

if not __debug__:raise RuntimeError("Enable assertions.")
ROOT=Path(__file__).resolve().parent

def add(a,b,r=1):return [(x+r*y)%3 for x,y in zip(a,b)]
def unit(n,j):return [int(i==j) for i in range(n)]
def mask(x):return [sum((v==k)<<j for j,v in enumerate(x))for k in (1,2)]
def trits(m,x,y):
    assert x&y==0 and (x|y)<1<<m
    return [(x>>i&1)+2*(y>>i&1) for i in range(m)]

class Solve:
    """Row reduction of the linear equations on the columns given."""
    def __init__(self,cols):
        n=len(cols);m=len(cols[0])
        v=[list(r)+unit(m,i)for i,r in enumerate(zip(*cols))]
        free=[];pivot=[]
        for j in reversed(range(n)):
            i=len(pivot)
            l=next((k for k in range(i,m)if v[k][j]),None)
            if l is None:free.append(j);continue
            r=[a*v[l][j]%3 for a in v[l]]
            v[l],v[i]=v[i],r
            for k in range(m):
                if k!=i:v[k]=add(v[k],r,-v[k][j])
            pivot.append(j)
        assert len(pivot)==m
        self.n=n;self.pivot=pivot;self.inv=[r[n:]for r in v]
        self.K=[]
        self.free=free[::-1]
        for j in self.free:
            a=unit(n,j)
            for k,r in zip(pivot,v):a[k]=-r[j]%3
            self.K.append(a)
    def solve(self,y):
        z=[0]*self.n
        for k,r in zip(self.pivot,self.inv):z[k]=sum(a*b for a,b in zip(y,r))%3
        return z

class Direct:
    def __init__(self,pair):
        A,B=self.pair=pair
        self.blocks=[]
        self.fixed=[]
        for tag,x in enumerate(pair):
            def put(i,e):
                return sum(1<<j for j in range(i,333,111)
                    if x[i]*(-1 if abs(x[i])==1 and j//3%3==e else 1)<0)
            self.fixed.append(sum(put(i,0)for i in range(111)
                               if abs(x[i])==3 or (tag==1 and i%37==0)))
            if not tag:
                self.middle=[put(0,t)for t in range(3)]
                self.axis=[put(37,t)+put(74,(-1-t)%3)for t in range(3)]
            left={j for j in range(111)if j%37 and abs(x[j])==1}
            while left:
                b=max(left)
                sites=[b,100*b%111,10*b%111]
                assert set(sites)<=left
                left.difference_update(sites)
                if not tag:
                    assert {111-j for j in sites}<=left
                    left.difference_update(111-j for j in sites)
                pick=[]
                for a in sites:
                    pick.append([put(a,q)+(0 if tag else put(111-a,(-q-(a%3!=0))%3))
                                 for q in range(3)])
                self.blocks.append((tag,b%3,pick))
            if not tag:self.n=len(self.blocks)
        self.m=m=len(self.blocks)
        # Use one representative for each unsigned cycle of lags.
        hits=set()
        self.lags=[]
        for i in range(1,111):
            if i%37 and i not in hits:
                self.lags.append(i)
                hits.update(i*u%111 for u in (1,10,100,-1,-10,-100))
        assert len(self.lags)==18
        self.slots=[k*u%333 for u in (1,100,10)for k in self.lags]+[37]
        self.zero=z=[0]*m
        c=z+[0]
        self.bias=self.linear(z,z,c,0)
        assert not any(self.bias[19:])
        colsC=[add(self.linear(z,z,unit(m+1,j),0),self.bias,-1)for j in range(m+1)]
        colsS=[add(self.linear(unit(m,j),z,c,0),self.bias,-1)for j in range(m)]
        colsP=[add(self.linear(z,unit(m,j),c,0),self.bias,-1)for j in range(m)]
        assert all(not any(v[19:])for v in colsC)
        assert all(not any(v[37:])for v in colsP)
        assert [v[37:]for v in colsS]==[v[19:37]for v in colsP]
        self.L=Solve([v[37:]for v in colsS])
        self.C=Solve([v[:19]for v in colsC])
        self.d=d=m-18
        assert len(self.C.K)==len(self.L.K)==d
        self.J=[]
        for v in self.L.K:
            self.J.append(self.L.solve([-sum(x*r[i]for x,r in zip(v,colsS))%3 for i in range(19,37)]))
        self.centre=self.C.solve([-v for v in self.bias[:19]])
        self.shift=add(self.C.solve([-v for v in self.linear(z,z,c,1)[:19]]),self.centre,-1)
        self.coeff=[]
        for s,p in list(zip(self.L.K,self.J))+[(z,p)for p in self.L.K]:
            r=self.linear(s,p,c,0)
            assert not any(r[19:])
            self.coeff.append(add(self.C.solve([-v for v in r[:19]]),self.centre,-1))

    def word(self,s,p,c,t):
        a,b=self.fixed
        a+=self.middle[t]+self.axis[c[-1]]
        for i,(tag,_,u)in enumerate(self.blocks):
            z=u[0][c[i]]+u[1][(c[i]+p[i])%3]+u[2][(c[i]-p[i]+s[i])%3]
            if tag:b+=z
            else:a+=z
        return a,b
    def R(self,pair,h):
        a,b=pair
        return [(lift.lag(a,s)+lift.lag(b,s)+2)//4%3 for s in h]
    def linear(self,s,p,c,t):
        v=self.word(s,p,c,t)
        a=add(self.R(v,[i+111 for i in self.slots]),self.R(v,self.slots),-1)
        return a[:18]+a[54:]+add(a[18:36],a[:18],-1)+add(add(a[:18],a[18:36]),a[36:54])

    def expand(self,x,y,t):
        d=self.d
        s=lift.value(self.zero,self.L.K,x[:d])
        p=lift.value(self.zero,self.J+self.L.K,x)
        c=lift.value(self.centre,self.coeff+self.C.K+[self.shift],x+y+[t])
        return self.word(s,p,c,t)
    def differences(self,x,y,t):
        q=self.R(self.expand(x,y,t),self.slots)
        return add(q[18:54],q[:18]*2,-1)

    def encode(self):
        m=self.m;d=self.d
        out=[self.n,m,*[j for _,j,v in self.blocks],*self.L.free]
        for r in self.L.K+self.J:out.extend(mask(r))
        zero=[0]*d
        assert not any(self.differences(zero*2,zero,0))
        e=[unit(2*d,j)for j in range(2*d)]
        vals=[self.differences(v,zero,0)for v in e]
        for j,v in enumerate(e):
            w=self.differences([2*u for u in v],zero,0)
            # Columns for the linear term, the skew central depth and
            # the d free offsets, followed by the quadratic contributions.
            lin=add(w,vals[j],-1)
            out.extend(mask(lin))
            out.extend(mask(add(self.differences(v,zero,1),vals[j],-1)))
            for i in range(d):
                out.extend(mask(add(self.differences(v,unit(d,i),0),vals[j],-1)))
            for i in range(j):
                y=self.differences(add(v,e[i]),zero,0)
                out.extend(mask(add(add(y,vals[j],-1),vals[i],-1)))
            out.extend(mask(add(vals[j],lin,-1)))
        return (' '.join(map(str,out))+'\n').encode()

def totals(M,rows):
    cnt=Counter();dist=Counter();counts=[0]*4
    final=[]
    for data in rows:
        *records,sums,acts,last=data.decode().splitlines()
        assert sums.startswith('scores ') and acts.startswith('actions ') and last.startswith('done ')
        diag=list(map(int,sums.split()[1:]))
        acc=list(map(int,acts.split()[1:]))
        l,r,inputs,tests,small,trials=map(int,last.split()[1:])
        assert sum(diag)==sum(acc)==tests and len(records)==trials
        for i,h in enumerate([inputs,tests,small,trials]):counts[i]+=h
        for i,c in enumerate(diag):dist[i]+=c
        for i,c in enumerate(acc):
            a,b=divmod(i,3)
            cnt[min(i,(-a%3)*3+(-b%3))]+=c
        for row in records:
            k,s,a,b,c,d=row.split()
            assert k=='trial'
            v=trits(2*M.d,int(a),int(b))
            z=trits(M.d+3,int(c),int(d))
            assert z[0] and z[1] and z[-1]==1
            g=z[0]
            def scale(q):return [h*g%3 for h in q]
            x=scale(v);y=scale(z[2:-1]);t=z[1]*g%3
            assert not any(M.differences(x,y,t))
            P=M.expand(x,y,t)
            a,b=[lift.decode(k)for k in P]
            assert a[0]==1 and all(a[-i]==-a[i]for i in range(1,333))
            assert all([sum(r[j::111])for j in range(111)]==list(q)for r,q in zip((a,b),M.pair))
            L=add(M.R(P,[h+111 for h in M.slots]),M.R(P,M.slots),-1)
            assert not any(L)
            rho,beta=divmod(int(s),3)
            u=100-g*rho*111
            w=-111*g*beta
            weight=sum(a[i]!=a[i*u%333]for i in range(333))+sum(b[i]!=b[(u*i+w)%333]for i in range(333))
            assert weight<=82
            # The linear and difference equations have passed. Test the
            # original lag equations on all 333 coordinates directly.
            lags=[sum(r[i]*r[i-j]for r in (a,b)for i in range(333))for j in range(333)]
            assert lags==[lift.lag(P[0],j)+lift.lag(P[1],j)for j in range(333)]
            assert any((h+2)%12 for h in lags[1:])
            key=sha256((' '.join(map(str,a+b))).encode()).hexdigest()
            final.append((weight,key,lags[1:7],sum(x!=-2 for x in lags[1:])))
    print('Counts',counts,'actions',sorted(cnt.items()),flush=True)
    print('Distances',[(i,dist[i]) for i in sorted(dist)if dist[i]],flush=True)
    print('Final trials',final,flush=True)
    return counts,cnt,dist

def run(root,cache,workers,check):
    exe=lift.compile_one(root,'reverse_check')
    stem=(ROOT/'reverse_check.cpp').read_bytes()
    for i,pair in enumerate(lift.words()):
        M=Direct(pair)
        raw=M.encode()
        token=sha256(stem+raw).hexdigest()
        size=3**(M.d-11)
        def one(a):
            b=min(a+1458,size)
            key=sha256(str((token,a,b)).encode()).hexdigest()
            path=cache/(key+'.reverse')if cache else None
            if path and path.exists():
                h,rec=path.read_bytes().split(b'\n',1)
                assert h.decode()==sha256(key.encode()+rec).hexdigest()
            else:
                p=subprocess.run([exe,str(a),str(b)],input=raw,check=True,capture_output=True)
                rec=p.stdout
                if path:
                    tmp=path.with_suffix('.new')
                    tmp.write_bytes(sha256(key.encode()+rec).hexdigest().encode()+b'\n'+rec)
                    tmp.replace(path)
            assert rec.splitlines()[-1].startswith(('done %d %d '%(a,b)).encode())
            return rec
        result=[]
        with ThreadPoolExecutor(max_workers=workers)as pool:
            for j,x in enumerate(pool.map(one,range(0,size,1458)),1):
                result.append(x)
                if j%10==0:print('Reverse',i,j,len(range(0,size,1458)),flush=True)
        counts,actions,dist=totals(M,result)
        assert counts==[[1446887,1151644,0,0],[3703192,4816921,8,2]][i]
        if check:
            # Compare weighted counts and totals of opposite actions.
            import changes
            label=sha256(changes.SOURCE.read_bytes()+b'\n'.join(
                (ROOT/'pairs.txt').read_bytes().splitlines()[2*i:2*i+2])+b'\n').hexdigest()
            acts=Counter();score=Counter()
            for a in range(0,size,1458):
                b=min(size,a+1458)
                h=sha256(str((label,a,b,41)).encode()).hexdigest()
                v,rec=(cache/(h+'.changes')).read_bytes().split(b'\n',1)
                assert v.split()[0].decode()==sha256(h.encode()+rec).hexdigest()
                for line in rec.decode().splitlines():
                    code,*t=line.split()
                    if code=='score':score[int(t[0])]+=int(t[1])
                    if code=='actions':
                        for j,k in enumerate(t):
                            l,r=divmod(j,3)
                            acts[min(j,(-l%3)*3+(-r%3))]+=int(k)
            assert score==dist and acts==actions
            print('Both methods agree at every distance and on the action counts up to sign.',flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--cache',type=Path)
    p.add_argument('--compare',action='store_true',help='check against the completed changes.py cache')
    a=p.parse_args()
    if a.cache:a.cache.mkdir(parents=True,exist_ok=True)
    if a.compare and not a.cache:p.error('Use the cache from changes.py to compare.')
    assert a.workers>0
    with TemporaryDirectory()as tmp:run(Path(tmp),a.cache,a.workers,a.compare)
if __name__=='__main__':main()
