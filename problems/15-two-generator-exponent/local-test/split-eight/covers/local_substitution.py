"""Import verified local even relation spaces using equivariant substitution."""
from test import Covers,C,folder,bits,xor,I,mul,rank_two
from random import Random
from pathlib import Path
from functools import lru_cache
import sys,json
sys.path.insert(0,str(folder.parent))
from regular import run as local_rows
from compressed import decompose
from sylow import table
MASK=(1<<64)-1
def packed(vals):return (C.c_uint64*(2*len(vals)))(*(a for v in vals for a in (v&MASK,v>>64)))
class Sub:
    def __init__(self):
        self.c=c=Covers();self.G=c.G;self.ids=c.ids
        self.lib=c.lib;self.lib.form82.argtypes=[C.POINTER(C.c_uint64),C.c_int,C.POINTER(C.c_uint64),C.POINTER(C.c_uint64)]
        self.loc={};self.r={};self.v={}
        for n in (32,96):
            self.loc[n]=decompose(n)[1]
            self.r[n]=local_rows(n,export=True)
            width=(n*(n+1)//2+63)//64
            self.v[n]=[(C.c_uint64*width).from_buffer_copy(v.to_bytes(8*width,'little')) for v in self.r[n]]
        self.gl=[j for j in range(256) if rank_two(j)]
        self.Ginv={g:next(h for h in self.gl if table[g][h]==I) for g in self.gl}
    @lru_cache(4096)
    def image(self,n,g,col,starts):
        c=self.c;a,s=self.G[g];si=self.Ginv[s];vals=[]
        for v,h in self.loc[n]:
            hh=table[table[s][h]][si];w=table[table[s][v]][col]^a^table[hh][a]
            vals.append(xor(c.p[self.ids[mul((w,hh),self.G[t])]] for t in starts))
        return packed(vals)
    def value(self,n,j,g,col,starts):
        out=(C.c_uint64*164)()
        self.lib.form82(self.image(n,g,col,tuple(starts)),n,self.v[n][j],out)
        t=0
        for k in range(81,-1,-1):t=(t<<(82-k))|((int(out[2*k])|(int(out[2*k+1])<<64))>>k)
        return t
def run():
    sub=Sub();c=sub.c;G=c.G;rng=Random(20494);basis={};specs=[]
    u=c.p[0]^c.p[c.ids[I,I]];target=c.tens(u,u)
    def reduce(v):
        trace=0
        while v and (p:=basis.get(v.bit_length())) is not None:v^=p[0];trace^=p[1]
        return v,trace
    for ct in range(1,70001):
        if ct%12==1:
            n=rng.choice([32,96,96]);g=rng.randrange(len(G));col=rng.choice(sub.gl)
            starts=tuple(rng.randrange(len(G)) for _ in range(rng.choice([1,1,2,2,3,5])))
        j=rng.randrange(len(sub.r[n]))
        spec=(n,j,g,col,*starts)
        v,tr=reduce(sub.value(n,j,g,col,starts))
        if v:basis[v.bit_length()]=(v,tr^(1<<len(specs)));specs.append(spec)
        if ct%2000:continue
        v,tr=reduce(target);print('local substitutions',ct,'rank',len(basis),'residual',v.bit_count(),flush=True)
        if not v:
            data=[specs[i] for i in bits(tr)]
            assert xor(sub.value(n,j,g,col,starts) for n,j,g,col,*starts in data)==target
            (folder/'local-certificate.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
            print('ELIMINATED by',len(data),'substitution rows',flush=True);return
    print('Bounded local substitution test inconclusive.')
    return {k:v[0] for k,v in basis.items()},target
if __name__=='__main__':run()
