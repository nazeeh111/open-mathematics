"""Exact bounded top-four Poisson regret lower witness; stdlib only."""
from fractions import Fraction as Q
from math import factorial

CAPACITY = 4
STEPS = 16384
SCALE = 1000
GRID = 10**12
ATOMS = ((256,2335),(410,1815),(498,1675),(608,965),(1000,2300))
TARGET = Q(2708,10000)
FINITE_TARGET = Q(2706,10000)
FINITE_CUTOFF = 100000


def online_upper(steps=STEPS):
    assert steps*SCALE >= sum(l for _,l in ATOMS)
    assert GRID%SCALE == 0
    v=[0]*5
    for _ in range(steps):
        updated=[0]
        for j in range(1,5):
            d=v[j]-v[j-1]
            numerator=sum(l*max(0,a*(GRID//SCALE)-d) for a,l in ATOMS)
            updated.append(v[j]+(numerator+steps*SCALE-1)//(steps*SCALE))
        v=updated
    return Q(v[4],GRID)


def prophet_lower():
    ans=Q(0); previous=0
    for i,(a,_) in enumerate(ATOMS):
        rate=Q(sum(l for _,l in ATOMS[i:]),SCALE)
        exp_lower=sum(rate**j/factorial(j) for j in range(65))
        deficit=sum((4-j)*rate**j/factorial(j) for j in range(4))
        ans+=Q(a-previous,SCALE)*(4-deficit/exp_lower)
        previous=a
    return ans


def main():
    if not __debug__: raise SystemExit('Run without -O.')
    assert all(0<a<=SCALE and l>0 for a,l in ATOMS)
    assert list(ATOMS)==sorted(ATOMS)
    online=online_upper(); prophet=prophet_lower(); gap=prophet-online
    exposure=Q(sum(a*l for a,l in ATOMS),SCALE*SCALE)
    assert gap > TARGET
    assert gap-4*exposure/FINITE_CUTOFF > FINITE_TARGET
    # Decimal output is descriptive; only exact comparisons establish claims.
    print('Poisson bounded four-selection regret > 0.2708.')
    print('Finite additive gap > 0.2706 for every N >= 100000.')
    print('online upper:',float(online),'prophet lower:',float(prophet),'gap lower:',float(gap))
    print('finite gap lower:',float(gap-4*exposure/FINITE_CUTOFF))

if __name__=='__main__': main()
