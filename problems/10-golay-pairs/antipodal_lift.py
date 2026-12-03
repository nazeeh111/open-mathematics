"""Ordinary polynomial replay of sparse antipodal folds at arbitrary odd half-length."""
from argparse import ArgumentParser
import json
import sys
from golay_support import inverse, product, remainder, star


def rotate(w,k,p):
    k%=p
    return ((w<<k)&((1<<p)-1))|(w>>(p-k))


def cyclic_product(a,b,p):
    v=product(a,b)
    return (v&((1<<p)-1)) ^ (v>>p)


def cumulative(w,p):
    step=1
    while step<p:
        w ^= w<<step
        step*=2
    return w&((1<<p)-1)


def defect(s,t,p):
    n=2*p
    v=s&t
    return product(s,t)^cumulative(v^(v<<n),2*n)^(1<<(n-1))


def lifts(p,d,audit=False):
    n=2*p
    m=p//2
    h=(1<<p)-1
    assert d.bit_length()<=p and d==star(d,p) and d>>m&1 and p%2==1
    inv=inverse(d,(1<<p)|1)
    if inv is None:return 'nonunit',0,[]
    e=rotate(inv,-1,p)
    mult=cyclic_product(inv,e,p)
    lo=1
    for i in range(m):
        if (1^(lo>>i)^(d>>i))&1:
            lo|=1<<(p-1-i)
    s0=lo|((lo^d)<<p)
    j=(1<<n)-1
    t0=remainder(inverse(s0,j)<<(n-1),j)
    if not t0&1:t0^=j
    assert ((t0^(t0>>p))&h)==e
    raw=defect(s0,t0,p)
    assert (raw&j)==raw>>n
    rhs=(raw^(raw>>p))&h
    # Cache S0 times rotated multipliers in the cyclic ring of width 2p.
    sv=cyclic_product(s0,mult,n)
    mask=mult
    correction=d|(d<<p)
    multiplier=[]
    sv_high=[]
    for i in range(p):
        multiplier.append(mask)
        sv_high.append(sv>>p)
        sv=rotate(sv,1,n)^(correction if mask>>(p-1) else 0)
        mask=rotate(mask,1,p)
    all_correction=cyclic_product(s0,h,n)>>p
    pivots={}
    kernel=[]
    changes=[]
    for i in range(1,m+1):
        k=p-1-i
        u=(1<<i)|(1<<k)
        v=multiplier[i]
        high=sv_high[i]^(rotate(t0,i,n)>>p)
        if k!=i:
            v^=multiplier[k]
            high^=sv_high[k]^(rotate(t0,k,n)>>p)
        if v&1:
            v^=h
            high^=all_correction
        col=high^rotate(v,i,p)
        if i!=k:col^=rotate(v,k,p)
        col^=cumulative((d&v)^(e&u),p)
        if ((lo&v)^(t0&u)^(u&v)).bit_count()%2:col^=h
        ds=u|(u<<p)
        dt=v|(v<<p)
        if audit:
            diff=raw^defect(s0^ds,t0^dt,p)
            assert (diff&j)==diff>>n and col==(diff^(diff>>p))&h
        changes.append((ds,dt))
        label=1<<(i-1)
        while col and col.bit_length() in pivots:
            w,comb=pivots[col.bit_length()];col^=w;label^=comb
        if col:pivots[col.bit_length()]=col,label
        else:kernel.append(label)
    point=0
    while rhs:
        if rhs.bit_length() not in pivots:return 'inconsistent',len(kernel),[]
        w,comb=pivots[rhs.bit_length()]
        rhs^=w;point^=comb
    def change(sel):
        s=t=0
        while sel:
            low=sel&-sel;sel^=low
            ds,dt=changes[low.bit_length()-1];s^=ds;t^=dt
        return s,t
    ds,dt=change(point);s=s0^ds;t=t0^dt
    deltas=[change(v) for v in kernel]
    kept=[]
    for i in range(1<<len(kernel)):
        if i:
            ds,dt=deltas[(i&-i).bit_length()-1]
            s^=ds;t^=dt
        if defect(s,t,p)==0:kept.append((s,t))
    return 'consistent',len(kernel),kept


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('half',type=int)
    cli.add_argument('--audit',action='store_true')
    args=cli.parse_args()
    counts=dict(nonunit=0,inconsistent=0,consistent=0,assignments=0,hits=0)
    for line in sys.stdin:
        fold=int(line.strip(),16)
        st,dim,pairs=lifts(args.half,fold,args.audit)
        counts[st]+=1
        if st=='consistent':counts['assignments']+=1<<dim
        for s,t in pairs:
            print(hex(fold),hex(s),hex(t),flush=True)
            counts['hits']+=1
    print(json.dumps(counts),file=sys.stderr)
