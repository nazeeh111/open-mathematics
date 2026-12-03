"""Exact e2 high-valuation repeating-mask inputs and independent sign replay."""
from pathlib import Path
import json
import sys
from collections import Counter

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from signs_mod8 import classify
from golay_support import product

F,G=0x17ce7d,0x1b4e5b


def rem(a,b):
    while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a


def affine_rows(divisor):
    base=(1<<41)-1
    flips=[(1<<i)|(1<<(81-i)) for i in range(1,41)]
    residues=[rem(x,divisor) for x in flips];rhs=rem(base,divisor);pivots={}
    for k in range(divisor.bit_length()-1):
        row=sum(((x>>k)&1)<<j for j,x in enumerate(residues));value=(rhs>>k)&1
        while row:
            j=(row&-row).bit_length()-1
            if j not in pivots:pivots[j]=(row,value);break
            other,bias=pivots[j];row^=other;value^=bias
        else:assert not value
    def extend(x,affine):
        for j in sorted(pivots,reverse=True):
            row,bias=pivots[j]
            if ((row&x).bit_count()%2)^(bias if affine else 0):x^=1<<j
        return x
    def image(x):
        out=0
        for j,f in enumerate(flips):
            if x>>j&1:out^=f
        return out
    fixed=base^image(extend(0,True))
    ds=[image(extend(1<<j,False)) for j in range(40) if j not in pivots]
    assert len(ds)==20 and not rem(fixed,divisor)
    assert fixed&1 and fixed^int(f'{fixed:082b}'[::-1],2)==(1<<82)-1
    return fixed,ds


def inputs():
    u1=product(F,F);u2=product(F,G);u3=product(G,G)
    lines=[]
    for label,u in enumerate((u1,u2,u3)):
        a,ds=affine_rows(u)
        lines.append(' '.join([str(label),str(len(ds)),f'{a:x}',*[f'{x:x}' for x in ds],f'{u1:x}',f'{u2:x}']))
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    if len(sys.argv)==1:
        print(inputs(),end='')
    else:
        outcomes=Counter();seen=set()
        for line in Path(sys.argv[1]).read_text().splitlines():
            if not line.startswith('pair '):continue
            _,label,seed,ss,tt=line.split();s,t=int(ss,16),int(tt,16)
            assert (s,t) not in seen;seen.add((s,t))
            assert product(s,t)==product((1<<164)-1,s&t)
            status,data=classify(164,s,t,20);outcomes[status]+=1
            if status in ('signs','unknown'):print('ATTENTION',line,status,data,flush=True)
        print(json.dumps(dict(pairs=len(seen),sign_status=outcomes)),flush=True)
