"""Replay an integral dependence in all five edge-orbit coordinate systems."""
from collections import Counter
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
from canonical import I,determinant,multiply

def square_planes(sl, matrices, family="image"):
    image=sorted({tuple(sorted({a^matrices[h][a] for a in range(256)}))
                  for h in sl if h!=I and matrices[h][h]==I})
    def transpose(a):
        return (a&195) | ((a&12)<<2) | ((a&48)>>2)
    kernel=sorted(tuple(sorted(transpose(a) for a in p)) for p in image)
    assert len(image)==len(kernel)==5 and not set(image)&set(kernel)
    return {"image":image,"kernel":kernel,"both":image+kernel}[family]

def certificate_records():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cert=json.loads((HERE/"full-weights.json").read_text())
    assert len(cert['seeds'])==len(set(cert['seeds']))==115 and len(cert['sum'])==10463
    sl=[s for s in range(256) if determinant(s)==1]
    m={s:[multiply(s,v) for v in range(256)] for s in sl}
    identity=(0,I)
    def mul(x,y):return x[0]^m[x[1]][y[0]],m[x[1]][y[1]]
    gens=[(I,I),(0,45),(0,47)]
    for v,h in gens[:]:
        hi=next(u for u in sl if m[h][u]==I)
        gens.append((m[hi][v],hi))
    def chain(w,good=False):
        q=identity
        for c in w:q=mul(q,gens["xadXAD".index(c)])
        if good:assert q==(I,I)
        else:
            q2=mul(q,q)
            assert q2!=identity and mul(q2,q2)==identity
            assert q[1]!=I or not determinant(q[0])
        v=identity; cnt=Counter()
        for c in w*4:
            j="xadXAD".index(c);u=mul(v,gens[j])
            if j%3==0:
                cnt[v if j==0 else u,0]+=1 if j==0 else -1
            else:
                cnt[v,j%3]+=1;cnt[u,j%3]-=1
            v=u
        assert v==identity
        return {k:n for k,n in cnt.items() if n}
    C=[chain(w) for w in cert['seeds']]
    records=[(k,(a,h),C[j]) for k,j,a,h in cert['sum']]
    records.append((-1,identity,chain('x',True)))
    return cert, sl, m, mul, records


def main():
    cert, sl, m, mul, records = certificate_records()
    planes = square_planes(sl, m)
    raw=Counter()
    for k,g,c in records:
        for (v,t),n in c.items():
            raw[mul(g,v),t]+=k*n
    residual=sorted((e,n%4) for e,n in raw.items() if n%4)
    assert residual and residual[0]==(((0,20),1),1)
    print("First nonzero ungrouped linear coordinate ((A,h),edge type), coefficient modulo four:",residual[0])
    if '--kernel' in sys.argv:planes=square_planes(sl,m,"kernel")
    for B in planes:
        mins=[min(a^b for b in B) for a in range(256)];acc=Counter()
        for k,g,c in records:
            grouped=Counter();pair=Counter()
            for (v,t),n in c.items():
                a,h=mul(g,v)
                key=(mins[a],h,t)
                grouped[key]+=n
                if n%2:pair[key]+=1
            for key,n in grouped.items():
                acc[key]+=k*(n-pair[key]*(pair[key]-1))
        residuals=[(k,n%4) for k,n in sorted(acc.items()) if n%4]
        if "--kernel" in sys.argv:
            assert len(residuals)=={1:2146,4:2206,5:2149,6:2179,7:2191}[B[1]]
            print("Common-kernel plane",B[1],"nonzero projected coordinates",len(residuals),"first",residuals[:1])
        else:
            assert not residuals,B
    if "--kernel" in sys.argv:return
    print(len(cert['sum']),"terms on",len(cert['seeds']),"bad seed words reproduce the target in all 14400 coordinates.")

if __name__=="__main__":main()
