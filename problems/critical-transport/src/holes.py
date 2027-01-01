"""The costs of pinning an inner component. Direct triangular-height enumeration."""
import itertools
from fractions import Fraction
import json
def evaluate(pinned):
    center=(0,0)
    ring=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    allsites=set([center,*ring])
    edges={tuple(sorted((v,(v[0]+i,v[1]+j)))) for v in allsites for i,j in ring}
    total=selfv=cross=Fraction(0)
    for h in itertools.product(range(-1,2),repeat=6):
        for c in ([0] if pinned else range(-2,3)):
            H=dict(zip(ring,h));H[center]=c
            d=[abs(H.get(v,0)-H.get(w,0)) for v,w in edges]
            if max(d)>1:continue
            assert sum(d)%2==0
            wt=Fraction(1,2**(sum(d)//2))
            total+=wt
            selfv+=wt*h[0]**2
            cross+=wt*h[0]*h[3]
    return list(map(str,(total,selfv/total,cross/total)))
if __name__=='__main__':
    v=[evaluate(False),evaluate(True)]
    assert v==[['5195/1024','1138/5195','113/5195'],['7813/2048','1563/7813','25/7813']]
    print(json.dumps(dict(columns=['partition','diagonal','opposite'],filled=v[0],pinned=v[1]),indent=2))
