"""Recover concrete ordered rows showing sharpness of the two tests.

Bit i in either row code is 1 for the negative sign. The output records
the positive lag indices at which the next divisibility test fails.
It depends on the length-82 masks but verification of the output does not.
"""
import json
from pathlib import Path
from modular import check_parity, lifts, raw_lags, smaller, parity
from replay import lag, ones, star

if not __debug__:
    raise RuntimeError("enable assertions")


def samples():
    # For each short mask, solve the affine map on sign parameters.
    pairs={}
    for a,b in sorted(smaller(41,None)):
        signs=parity(82,a,b)
        if signs is None:
            continue
        z,K=signs

        def bits(x):
            return sum((c//16%2)<<i for i,c in enumerate(check_parity(82,a,b,x),1))

        c=bits(z)
        solutions={c:z}
        for k in K:
            y=bits(z^k)^c
            if not y:
                continue
            solutions.update({v^y:t^k for v,t in solutions.items()})
        for v,x in solutions.items():
            pairs.setdefault(v,lifts(82,a,b,x))
    assert len(pairs)==8706
    return pairs


def embed(x,y,even):
    def place(c):
        return sum(1<<(k*(2 if even else 1)) for k in lag.ones(c))
    a,b=place(x),star(place(y),164)
    return a|b,a|(b^star(place(ones(82)),164))


def trials():
    pairs=samples()
    small=[[j] for j in (2,4,14,20,28,34)]+[
        [6,22,30],[16,18,24],[3,12,21,27,36],[10,26,42,58,74]]
    large=small+[[j] for j in (8,40,56,68)]+[[32,48,60]]
    out={}
    for n,sets in [(82,small),(164,large)]:
        m=16 if n==82 else 32
        seen=set()
        rows=[]
        for i,s in enumerate(sets):
            assert not seen.intersection(s)
            seen.update(s)
            even=i>=len(small)
            u=sum(1<<(k//(2 if even else 1)) for k in s)
            x,y=pairs[u]
            if n==164:
                x,y=embed(x,y,even)
            values=list(raw_lags(n,x,y))
            assert all(v%m==0 for v in values)
            assert [i for i,a in enumerate(values,1) if a%(2*m)]==s
            rows.append([hex(x),hex(y),s])
        out[str(n)]=rows
    special=[
        [2,10,14,16,24,26,28,30,34],
        [12,16,28,32,36,48,52,64,72],
        [2,10,12,14,16,18,20,22,30,32,36,38,42,46,48,50,52,54,64,72],
        [4,12,20,28,36],
        [4,12,16,18,22,24,26,28,34,36,38,42,46,50,54]]
    out['odd']=[]
    vector_sum=0
    for s in special:
        z=sum(1<<j for j in s)
        vector_sum^=z
        even=z not in pairs
        u=sum(1<<(j//(2 if even else 1)) for j in s)
        x,y=embed(*pairs[u],even)
        values=list(raw_lags(164,x,y))
        assert all(a%32==0 for a in values)
        assert [i for i,a in enumerate(values,1) if a%64]==s
        out['odd'].append([hex(x),hex(y),s])
    assert vector_sum==0 and len(special)==5
    return out


if __name__=='__main__':
    result=trials()
    path=Path(__file__).resolve().parent/'certified'/'necessity.json'
    import sys
    if '--print' in sys.argv or not path.is_file():
        print(json.dumps(result,indent=1))
    else:
        assert json.loads(path.read_text())==result
        print('sharpness examples checked:',{k:len(v) for k,v in result.items()})
