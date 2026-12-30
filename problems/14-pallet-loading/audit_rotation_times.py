"""Independent check of unwrapped intervals and their physical coordinates."""
from collections import Counter
from math import gcd
from round_loss import Board, _lane, capacity, minimum, rotation_rate


def schedule(s,f,a,b,d):
    """Enumerate admissible starts and greedily keep every available one."""
    H=s*b+f*a
    last=0
    starts=[]
    for j in range(d):
        for x in range(f+1):
            y=j*H+a*x
            if y>=last:
                starts.append(y)
                last=y+s*b
        if j+1<d:
            for z in range(s-1,0,-1):
                y=(j+1)*H-z*b
                if y>=last:
                    starts.append(y)
                    last=y+s*b
    return starts


def verify():
    stats=Counter()
    for s in range(1,13):
        for f in range(3*s+4):
            for a,b in [(6*s+13,6*s+14),(5*s+9,5*s+12)]:
                d=3*s+5
                q=3*s+5
                p=q+3
                # Only the literal widths matter in this comparison.
                P=Board(a,b,p,q,max(s+1,f),s,1)
                assert P.delta>0
                J=f*a+s*b
                starts=schedule(s,f,a,b,d)
                assert len(starts)==capacity(s,f,d),(s,f,a,b,len(starts),capacity(s,f,d))
                for i,y in enumerate(starts):
                    period=(y+s*b-1)//J
                    assert minimum(s,f,i+1)==period+1
                    grids=_lane(P,f,d,i)
                    assert sum(g.rows for g in grids)==f+s
                    end=0
                    for g in grids:
                        assert g.y==end
                        left=-((end-y)//J)
                        right=-((end-y-s*b)//J)
                        assert g.x==i*P.U+P.delta*left
                        assert g.x+g.cols*g.w==(i+1)*P.U+P.delta*right
                        end+=g.rows*g.h
                    assert end==J
                    stats["lanes"]+=1
                c,M,n=rotation_rate(s,f)
                r=max(0,f%(s+1)-1)
                assert M*s<=n*r
                if r:
                    simple=(s+r-1)//r
                    assert M*simple>=n
                    stats["strict improvements"]+=M*simple>n
                stats["profiles"]+=1
    print("Unwrapped",stats,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify()
