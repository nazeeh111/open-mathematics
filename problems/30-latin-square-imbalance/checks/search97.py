"""Replay the successful order-97 restart. Its proof uses integers only.

The heuristic uses floating point. For exact certificate verification alone
run attainment.py, which is independent of the search.
"""
from math import exp
from attainment import lean_inputs, audit
from search82 import Generator


def orbit(t):
    return min(t%97, -t%97, 22*t%97, -22*t%97)


classes=sorted({orbit(t) for t in range(1,97)})
colors=[-1]+[classes.index(orbit(t)) for t in range(1,97)]
assert len(classes)==24


def differences(u):
    # For this symmetry the distance for edge color d is
    # 2*48*49 - 2*sum(48-j) over edges of that color with endpoints i<j.
    residual=[(2*48*49-3168)//2]*24
    for j,y in enumerate(u):
        for x in u[:j]:
            residual[colors[x-y]]-=48-j
    return residual


def proposal(u,d,i,j):
    out=d.copy()
    for k in range(j):
        if k!=i:
            w=j-max(k,i)
            out[colors[u[i]-u[k]]]+=w
            out[colors[u[j]-u[k]]]-=w
    return out


def energy(residual):
    return sum(x*(x-1) for x in residual)


def layout(u):
    p=[48]*97
    for i,x in enumerate(u):
        p[x],p[22*x%97]=i,96-i
    return p


def replay():
    # Support and state before the shuffle of restart 14225 starting from seed 71366542.
    mask=7334084153252
    rng=Generator(1385457512181872791)
    u=[x for j in range(1,49) if mask >> j & 1 for x in (j,97-j)]
    assert len(u)==48 and sorted(layout(u))==list(range(97))
    for i in range(47,0,-1):
        j=rng.below(i+1)
        u[i],u[j]=u[j],u[i]
    best=u.copy()
    record=energy(differences(best))
    for rep,initial in enumerate([180,6,18,6,18,6]):
        if rep and (record>35 or (rep>=3 and record>18)):
            break
        u=best.copy()
        d=differences(u)
        score=energy(d)
        for phase in range(96):
            T=initial*((0.53 if rep else 1.18)/initial)**(phase/95)
            for _ in range(47250//(195 if rep else 96)):
                i=rng.below(47)
                j=i+1
                if rng.draw()&15==0 and j+1<48 and i>=1:
                    j+=rng.below(min(6,48-j))
                new=proposal(u,d,i,j)
                value=energy(new)
                if value>score and (value-score>19*T or
                        rng.draw()>=(1<<32)*exp((score-value)/T)):
                    continue
                u[i],u[j]=u[j],u[i]
                d,score=new,value
                if value<record:
                    best,record=u.copy(),value
                    assert differences(u)==d
                if value==0:
                    return u,layout(u)
    raise RuntimeError(f"Restart did not reproduce the hit. Lowest energy was {record}.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    u,p=replay()
    assert p==lean_inputs()[97]
    _, value=audit(p)
    print("Lower arguments", *u)
    print("Reproduced the order-97 certificate with imbalance", value)
