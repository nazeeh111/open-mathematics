"""Exact quadratic compression of the one-orbit universal kernel."""
from pathlib import Path
from collections import deque
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sylow import I,setup,mul,rank_two

def bits(v):
    while v:
        b=v&-v;yield b.bit_length()-1;v^=b
def xor(xs):
    t=0
    for x in xs:t^=x
    return t
def decompose(size):
    _,gens=setup(size);e=(0,I);group=[e];ids={e:0}
    for g in group:
        for s in gens:
            t=mul(g,s)
            if t not in ids:ids[t]=len(group);group.append(t)
    assert len(group)==size
    return gens,group,ids
def linear(size):
    gens,group,ids=decompose(size)
    steps=[[ids[mul(s,g)] for g in group] for s in gens]+[[ids[mul(g,s)] for g in group] for s in gens]
    piv={};Q=deque();bad=[];e=group[0];accepted=[]
    for q,g in enumerate(group):
        h=mul(g,g)
        if mul(h,h)!=e or (g[1]==I and rank_two(g[0])):continue
        bad.append(q)
        if h!=e:Q.append((0,q,ids[h],ids[mul(h,g)]))
    while Q:
        seq=Q.popleft();v=xor(1<<i for i in seq)
        while v and (p:=piv.get(v.bit_length()-1)) is not None:v^=p
        if v:
            piv[v.bit_length()-1]=v;accepted.append(seq)
            for s in steps:Q.append(tuple(s[i] for i in seq))
    if '--basis' in sys.argv:
        Path(__file__).with_name(f'linear-{size}.json').write_text(json.dumps(accepted,separators=(',',':'))+'\n')
    print('order',size,'linear norm rank',len(piv),'quotient dimension',size-len(piv),flush=True)
    p=[];rem=[];rank=0
    for i in range(size):
        if i in piv:
            p.append(xor(p[j] for j in bits(piv[i]^(1<<i))))
        else:
            p.append(1<<rank);rem.append(i);rank+=1
    return group,ids,bad,p,rem
def solve(size):
    group,ids,bad,p,rem=linear(size);D=len(rem)
    if '--rank-only' in sys.argv:return
    # Use a fixed (ordered) section of W→Y. The projected central tensor
    # need not be diagonal or symmetric for noncentral original elements.
    def tensor(a,b):return xor(b<<(D*i) for i in bits(a))
    bas={}
    def reduce(v):
        while v and (w:=bas.get(v.bit_length())) is not None:v^=w
        return v
    def put(v):
        if v:=reduce(v):bas[v.bit_length()]=v
    def norm_orbit(i,per):
        a=i;b=per[i];c=per[b];d=per[c]
        return a,b,c,d
    def normword(raw):
        s=t=v=0
        for i in raw:
            t^=tensor(v,p[i]);v^=p[i];s^=1<<i
        assert v==0
        return (s<<(D*D))^t
    goal=ids[I,I];x=p[0]^p[goal];target=tensor(x,x)
    for ct,q in enumerate(bad,1):
        per=[ids[mul(group[q],g)] for g in group]
        orb=[norm_orbit(i,per) for i in range(size)]
        for i,oi in enumerate(orb):
            put(normword(oi))
            put(xor(tensor(p[a],p[a]) for a in oi))
            for j in range(i):
                oj=orb[j]
                put(normword(k for pair in zip(oj,oi) for k in pair))
                put(xor(tensor(p[a],p[b])^tensor(p[b],p[a]) for a,b in zip(oi,oj)))
        if not reduce(target):
            print('ELIMINATED at bad element',ct,'rank',len(bas),flush=True);return
        if ct%10==0:print('checked',ct,'of',len(bad),'rank',len(bas),flush=True)
    print('SURVIVES all bad elements; exact kernel log2 order',size+D*(D+1)//2-len(bas),flush=True)
if __name__=='__main__':solve(int(sys.argv[1]))
