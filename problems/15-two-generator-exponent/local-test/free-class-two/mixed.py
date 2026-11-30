"""Test mixed norm rows after eliminating the regular linear coordinates."""
from pathlib import Path
from random import Random
import json,sys
from compressed import decompose,bits,xor,I,mul,rank_two

def build(size):
    gens,group,ids=decompose(size)
    rows=json.loads(Path(__file__).with_name(f'linear-{size}.json').read_text())
    echelon={};reductions=[]
    for seq in rows:
        v=xor(1<<i for i in seq);used=[]
        while v and (r:=echelon.get(v.bit_length()-1)) is not None:
            used.append(v.bit_length()-1);v^=r
        assert v;idx=v.bit_length()-1;echelon[idx]=v;reductions.append((idx,used))
    p=[];rem=[]
    for i in range(size):
        if i not in echelon:p.append(1<<len(rem));rem.append(i)
        else:p.append(xor(p[j] for j in bits(echelon[i]^(1<<i))))
    D=len(rem)
    def tensor(a,b):return xor(b<<(D*j) for j in bits(a))
    def canon(seq):
        t=v=0
        for i in seq:t^=tensor(v,p[i]);v^=p[i]
        assert not v
        return t
    pc={}
    for s,(idx,used) in zip(rows,reductions):
        pc[idx]=canon(s)^xor(pc[j] for j in used)
    c=[]
    for i in range(size):
        if i not in echelon:c.append(0)
        else:c.append(pc[i]^xor(c[j] for j in bits(echelon[i]^(1<<i))))
    bad=[i for i,g in enumerate(group) if mul(mul(g,g),mul(g,g))==group[0]
         and (g[1]!=I or not rank_two(g[0]))]
    return gens,group,ids,p,c,rem,bad,tensor,canon
def hunt(size):
    gens,group,ids,p,c,rem,bad,tensor,canon=build(size);D=len(rem)
    print('Lift section built, quotient dimension',D,flush=True)
    x=p[0]^p[ids[I,I]];target=tensor(x,x)
    basis={};sources=[]
    def red(v):
        trace=0
        while v and (b:=basis.get(v.bit_length())) is not None:v^=b[0];trace^=b[1]
        return v,trace
    def put(v,src):
        v,tr=red(v)
        if v:basis[v.bit_length()]=v,tr^(1<<len(sources));sources.append(src)
    def orb(q,i):
        out=[i]
        for k in range(3):out.append(ids[mul(group[q],group[out[-1]])])
        return out
    def b(a,d):return tensor(a,d)^tensor(d,a)
    rng=Random(20491)
    for ct in range(1,50001):
        q=rng.choice(bad)
        if rng.randrange(2)==0:
            i=rng.randrange(size);seq=orb(q,i)
            put(canon(seq)^xor(c[j] for j in seq),('single',q,i,i))
        else:
            i=rng.choice(rem);j=rng.choice(rem) if rng.randrange(8) else i
            t,u=[p[k] for k in orb(q,i)],[p[k] for k in orb(q,j)]
            if mul(group[q],group[q])==group[0]:
                row=(tensor(t[0]^t[1],t[0]^t[1]) if i==j else b(t[0]^t[1],u[0]^u[1]))
                tag='inv'
            else:
                row=xor(b(u[k],t[l]) for k in range(4) for l in range(k+1,4));tag='polar'
            put(row,(tag,q,i,j))
        if ct%2000:continue
        r,tr=red(target);print('mixed sampled',ct,'rank',len(basis),'residual',r.bit_count(),flush=True)
        if not r:
            data=[sources[i] for i in bits(tr)]
            Path(__file__).with_name(f'mixed-{size}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
            print('ELIMINATED with',len(data),'rows',flush=True);return
    print('Incomplete mixed sample')
if __name__=='__main__':hunt(int(sys.argv[1]))
