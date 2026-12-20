"""Integer certificate for the two length-37 margins of weight eight."""
from pathlib import Path
from collections import Counter
import json

if not __debug__:raise SystemExit('Run with assertions enabled.')

def verify():
    e=Path(__file__).resolve().parents[1]/'evidence'
    x,y=json.loads((e/'eight-pair.json').read_bytes())
    for v in x,y:
        assert len(v)==37 and all(type(t)is int for t in v)
        assert Counter(v)=={-5:1,-1:3,-3:15,3:18}
        assert sum(v)==1 and sum(t*t for t in v)==325
        assert sum(t%3!=0 for t in v)==4
        assert [(u,b)for u in range(1,37)for b in range(37)
                if all(v[i]==v[(u*i+b)%37]for i in range(37))]==[(1,0)]
    assert y==[x[(6*i+4)%37]for i in range(37)] and 6**2%37==36
    # First compute the signed correlation at every lag.
    z=[sum(x[i]*x[i-s]+y[i]*y[i-s]for i in range(37))for s in range(37)]
    assert z==[650]+36*[-18]
    # Next count directed differences of the projected negative supports.
    d=[0]*37
    for v in (x,y):
        a=[(9-t)//2 for t in v]
        assert sum(a)==166 and all(0<=b<=9 for b in a)
        for i,r in enumerate(a):
            for j,h in enumerate(a):
                d[(j-i)%37]+=r*h
    assert d==[9*165+167]+[9*165]*36
    print('Weight eight, length 37 only. All signed lags',*z,flush=True)
    return x,y

if __name__=='__main__':verify()
