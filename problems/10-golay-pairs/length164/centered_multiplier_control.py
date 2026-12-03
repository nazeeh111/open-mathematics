"""Compare the centered-selector system with direct products at positive lengths."""
import json
from pathlib import Path

from centered_multiplier import bilinear, choices, classify, product, solve, star


def masks(n,p,m):
    base,steps=choices(n,p,m)
    masks=[base]
    for step in steps:
        masks+=[x^step for x in masks]
    return masks,steps


def control(n,p,m):
    rows,steps=masks(n,p,m)
    j=(1<<n)-1
    h=(1<<(n-1)) if n%4==2 else 0
    sparse=[]
    exact=[]
    for s in rows:
        assert s^star(s,n)==j
        exact.extend((s,t) for t in rows if product(s,t)==product(j,s&t)^h)
        cs=[bilinear(n,s,t) for t in steps]
        target=bilinear(n,s,rows[0])^h^(h<<1)
        sparse.extend((s,rows[i]) for i in solve(cs,target))
    assert sorted(sparse)==sorted(exact)
    witnesses=sum(classify(n,s,t,12)[0]=="signs" for s,t in exact)
    assert witnesses>0
    print(n,len(rows),len(exact),witnesses)


if __name__=="__main__":
    receipt=json.loads(Path(__file__).with_name("centered_multiplier.json").read_text())
    for masks_hex,lags in receipt["lag_subsets"].items():
        s,t=(int(x,16) for x in masks_hex.split(","))
        u,v=s&~t,s&t
        endpoints=target=0
        for k in lags:
            starts=(u&(u>>k))|(v&(v>>k))
            assert starts.bit_count()%2==0
            endpoints^=starts^(starts<<k)
            target^=starts.bit_count()//2
        assert endpoints==0 and target%2==1
    print("Checked all three sign-parity contradictions")
    control(10,5,1)
    control(20,5,1)
