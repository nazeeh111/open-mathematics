"""Exercise the grouped exchange formulas on explicit, noncanonical schedules.

This bounded check replaces the compressed stages by a concrete list.
It is deliberately separate from the production certificate interface.
"""
from collections import Counter
from math import gcd
from random import Random

from audit_turns import check
from cyclic import verify_grids
from grouped_sweeps import GroupedReader, plans
from interlaced_columns import _data
from test_interlaced_columns import boxes


class Explicit:
    def __init__(self,t,requested):
        # Keep one drop for each change of the positive suffix length.
        levels=[(t.q,t.n)]
        before=(requested[0]*t.tau+t.L-1)//t.L
        levels.append((before,t.n))
        old=0
        self.kept=0
        for n in requested[1:]:
            after=(n*t.tau+t.L-1)//t.L
            old+=max(0,(before*t.L-n*t.tau-t.F+t.b-1)//t.b)
            if after!=before:
                total=(t.q-before)*(t.k*t.b+t.L)+(t.n-n)*(t.z*t.b-t.tau)
                direct=(t.q-before)*t.k+(t.n-n)*t.z-total//t.b
                self.kept+=max(0,direct)
                levels.append((after,n))
            before=after
        assert self.kept<=old and levels[-1]==(0,0)
        self.left=levels.__getitem__
        self.s=len(levels)-2
        self.improvement=old-self.kept


def replay(args,requested,stats):
    reader=GroupedReader(*args,plans(*args)[0])
    t=reader.t
    reader.stages=stages=Explicit(t,requested)
    reader.s=stages.s
    reader.P=(t.h-reader.s)*t.a
    reader.slots=1+2*reader.s+5*reader.T+3
    terminal=0
    for i in range(t.beta):
        phase=0
        if i<t.k:
            phase-=t.q*t.delta
        if i<t.z:
            phase-=t.n*(t.delta-t.a)
        terminal+=(t.W-phase)%t.a
    expected,rem=divmod(t.W*t.H-t.D*t.F-terminal*t.b,t.a*t.b)
    assert rem==0
    expected-=stages.kept
    grids=list(boxes(reader))
    check(*args,expected,grids)
    if stats["layouts"]%17==0:
        assert verify_grids(*args,expected,grids)
        assert not verify_grids(*args,expected+1,grids)
        stats["pairwise"]+=1
    drops=[requested[i]-requested[i+1] for i in range(len(requested)-1)]
    stats["nonbalanced"]+=int(max(drops)-min(drops)>1)
    stats["merged"]+=int(stages.s<len(drops))
    stats["strict_gain"]+=int(stages.improvement>0)
    stats["layouts"]+=1
    stats["boxes"]+=len(grids)
    stats["k=z" if t.k==t.z else "k>z" if t.k>t.z else "k<z"]+=1
    stats["no_stage_zero"]+=int(stages.left(1)[0]==t.q)
    stats["outer_bands"]+=int(max(t.k,t.z)<t.beta)


def main():
    rng=Random(128176)
    stats=Counter()
    groups=Counter()
    while sum(groups.values())<60:
        a=rng.randrange(9,50)
        b=rng.randrange(10*a,50*a)
        if gcd(a,b)!=1:
            continue
        m=rng.randrange(5,a)
        beta=rng.randrange(1,m)
        F=(-m*b)%a
        H=(m+beta)*b+F
        D=8*a+rng.randrange(1,a)
        t=_data(b+D,H,a,b,False)
        if not t or not 4<=t.n<=8:
            continue
        group=(t.k>t.z)-(t.k<t.z)
        if groups[group]>=20:
            continue
        groups[group]+=1
        J=-D*pow(b,-1,a)%a
        args=((t.q+t.n+1)*J+1)*b+D,H,a,b
        for mask in range(1<<(t.n-1)):
            seq=[t.n]+[j for j in range(t.n-1,0,-1) if mask&(1<<(j-1))]+[0]
            replay(args,seq,stats)
    print("Shapes by direction",dict(groups))
    print("Explicit schedules",dict(stats))


if __name__=="__main__":
    main()
