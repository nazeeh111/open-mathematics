"""Bounded test of equal-integral-count covers for the scaled split kernel."""
from pathlib import Path
from functools import lru_cache
from random import Random
from collections import Counter
import ctypes as C
import json,sys,tempfile,subprocess
folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder.parents[1]/'free-class-two'))
from compressed import decompose,bits,xor,I,mul,rank_two
class Covers:
    def __init__(self):
        _,G,ids=decompose(15360);self.G=G;self.ids=ids
        self.bad=[i for i,g in enumerate(G) if mul(mul(g,g),mul(g,g))==G[0] and
                  (g[1]!=I or not rank_two(g[0]))]
        self.order4=[i for i in self.bad if mul(G[i],G[i])!=G[0]]
        self.invol=[i for i in self.bad if mul(G[i],G[i])==G[0] and i!=0]
        self.bad4=set(self.order4);self.bad2=set(self.invol)
        rows=json.loads((folder.parents[1]/'free-class-two'/'linear-15360.json').read_text())
        piv={}
        for seq in rows:
            assert len(seq)==4 and all(0<=i<len(G) for i in seq)
            a,h=G[seq[0]];hi=(h>>6)|(h&60)|((h&3)<<6)
            assert mul((a,h),(self._matrix(hi,a),hi))==G[0]
            q=ids[mul(G[seq[1]],(self._matrix(hi,a),hi))]
            assert q in self.bad4 and self.cycles(q,seq[0])==seq
            v=xor(1<<i for i in seq)
            while v and (r:=piv.get(v.bit_length()-1)) is not None:v^=r
            assert v;piv[v.bit_length()-1]=v
        self.p=p=[];self.rem=[]
        for i in range(len(G)):
            if i not in piv:p.append(1<<len(self.rem));self.rem.append(i)
            else:p.append(xor(p[j] for j in bits(piv[i]^(1<<i))))
        self.d=len(self.rem);assert self.d==82
        self.tmp=tempfile.TemporaryDirectory();lib=Path(self.tmp.name)/'traces.so'
        subprocess.run(['c++','-O2','-shared','-fPIC',str(folder/'traces.cpp'),'-o',str(lib)],check=True)
        self.lib=C.CDLL(str(lib));self.pts=(C.c_uint64*(2*len(G)))(*(b for v in p for b in (v&((1<<64)-1),v>>64)))
        self.lib.trace82.argtypes=[C.POINTER(C.c_uint64),C.POINTER(C.c_int32),C.c_int,C.POINTER(C.c_uint64)]
        self.perms={}
    @staticmethod
    def _matrix(h,a):return mul((0,h),(a,I))[0]
    def mult(self,i,j):return self.ids[mul(self.G[i],self.G[j])]
    def cycles(self,q,i):
        i1=self.mult(q,i);i2=self.mult(q,i1);return [i,i1,i2,self.mult(q,i2)]
    @lru_cache(None)
    def subgroup(self,q,h):
        J=[0];seen={0}
        for i in J:
            for g in (q,h):
                k=self.mult(g,i)
                if k not in seen:seen.add(k);J.append(k)
                if len(J)>640:return []
        return sorted(J)
    def outtrace(self,seq,points=None):
        a=(C.c_int32*len(seq))(*seq);out=(C.c_uint64*164)()
        self.lib.trace82(self.pts if points is None else points,a,len(seq),out)
        # On symmetric final tensors, the upper triangle determines the rest;
        # the same linear projection can be used on individual nonsymmetric terms.
        t=0
        for j in range(81,-1,-1):t=(t<<(82-j))|((int(out[2*j])|(int(out[2*j+1])<<64))>>j)
        return t
    @lru_cache(None)
    def Jorbits(self,q,h,k):
        seen=set();reps=[]
        for i in self.subgroup(q,h):
            if i not in seen:
                o=self.cycles(k,i);reps.append(o);seen.update(o)
        return reps
    def cover(self,q,h,starts):
        ws=[]
        for k in (q,h):
            seq=[];os=self.Jorbits(q,h,k)
            for phase in range(4):
                for st in starts:
                    seq.extend(self.mult(o[phase],st) for o in os)
            ws.append(seq)
        assert ws[0] and Counter(ws[0])==Counter(ws[1])
        return self.outtrace(ws[0])^self.outtrace(ws[1])
    def tens(self,u,v):
        D=self.d
        return xor((v>>j)<<(j*D-j*(j-1)//2) for j in bits(u))
    def b(self,u,v):return self.tens(u,v)^self.tens(v,u)
    def eval(self,s):
        tag,q,h,*rest=s
        if tag=='cover':
            assert q in self.bad4 and h in self.bad4 and rest and all(0<=i<len(self.G) for i in rest)
            return self.cover(q,h,rest)
        i=h;j=rest[0]
        assert 0<=i<len(self.G) and 0<=j<len(self.G) and len(rest)==1
        assert (tag=='inv' and q in self.bad2) or (tag=='deco' and q in self.bad4)
        a=[self.p[k] for k in self.cycles(q,i)]
        b=[self.p[k] for k in self.cycles(q,j)]
        if tag=='inv':return self.tens(a[0]^a[1],a[0]^a[1]) if i==j else self.b(a[0]^a[1],b[0]^b[1])
        assert tag=='deco'
        return xor(self.tens(u,u) for u in a) if i==j else xor(self.b(u,v) for u,v in zip(a,b))
def search():
    c=Covers();rng=Random(20493);models=[];G=c.G;basis={};specs=[];perlin={}
    for q in c.order4:perlin.setdefault(G[q][1],[]).append(q)
    for n in range(600):
        q=rng.choice(c.order4);h=rng.choice(rng.choice([c.order4,perlin[G[q][1]]]))
        J=c.subgroup(q,h)
        if J and len(J)>4:models.append((q,h))
    print('pool of',len(models),'pair subgroups',Counter(len(c.subgroup(q,h)) for q,h in models),flush=True)
    v=c.p[0]^c.p[c.ids[I,I]];target=c.tens(v,v)
    def reduce(x):
        tr=0
        while x and (s:=basis.get(x.bit_length())) is not None:x^=s[0];tr^=s[1]
        return x,tr
    for ct in range(1,40001):
        j=rng.randrange(10)
        if j<6:
            q,h=rng.choice(models);st=rng.randrange(len(G))
            spec=('cover',q,h,st) if j<3 else ('cover',q,h,st,rng.randrange(len(G)))
        else:
            q=rng.choice(c.invol if j<8 else c.order4);i=rng.choice(c.rem)
            k=i if rng.randrange(4)==0 else rng.choice(c.rem)
            spec=('inv' if j<8 else 'deco',q,i,k)
        v,tr=reduce(c.eval(spec))
        if v:basis[v.bit_length()]=(v,tr^(1<<len(specs)));specs.append(spec)
        if ct%1500:continue
        v,tr=reduce(target)
        print('sampled',ct,'rank',len(basis),'target residual',v.bit_count(),flush=True)
        if not v:
            data=[specs[j] for j in bits(tr)]
            assert xor(c.eval(s) for s in data)==target
            (folder/'certificate.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
            print('ELIMINATED by',len(data),'rows',Counter(s[0] for s in data),flush=True);return
    print('Bounded sample inconclusive.')
    (folder/'valid-basis.json').write_text(json.dumps(specs,separators=(',',':'))+'\n')
    return {k:v[0] for k,v in basis.items()},target
if __name__=='__main__':search()
