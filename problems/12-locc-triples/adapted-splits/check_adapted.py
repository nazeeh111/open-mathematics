"""Verify failure of all controlled candidates on one exact input."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent / "feedback-chart/controlled-split"))
from balanced_inputs import encodings
from check_imprimitive_graph import inverse, multiply
from check_joint import Interval
from check import ZERO, interval, projection, ppt_certificate, separate

PARAMS = (2, 3, 4, 1, 2, 3, -1, 2, -3)


def cross(u, v):
    return tuple(u[(j+1)%3]*v[(j+2)%3]-u[(j+2)%3]*v[(j+1)%3] for j in range(3))


def direction(v):
    pivot = max(v, key=abs)
    assert pivot
    return tuple(Q(a)/pivot for a in v)


def candidates(extra=False):
    x,y,z,*tail = map(Q, PARAMS)
    axes = ((0,-y,x),(z,0,-1/x),(-1/z,1/y,0))
    m = [[0,0,0],[tail[3],0,0],[tail[4],tail[5],0]]
    for i,tau in enumerate(tail[:3]):
        m[i][i] = (1+sum(a*a for a in axes[i])+sum(a*a for a in m[i])-tau*tau)/(2*tau)
    real_rows, control_rows, tag_rows, crosses = [], [], [], []
    for i,j,l in ((0,1,2),(1,2,0),(2,0,1)):
        r = axes[i][l]
        real_rows.append([axes[i][j]*m[j][k]+axes[j][i]*m[i][k] for k in range(3)])
        control_rows.append([int(k==j)-r*int(k==i) for k in range(3)])
        tag_rows.append([m[j][k]+m[i][k]/r for k in range(3)])
        crosses.append(cross(m[i],m[j]))
    inv = inverse(real_rows)
    inverse(control_rows)
    inverse(tag_rows)
    for edge in range(3):
        k = direction(cross(control_rows[edge-2],control_rows[edge-1]))
        n=tag_rows[edge]
        v=cross(n, (1,0,0))
        u=cross(n,v)
        rhs=[[k[(i+2)%3]*value for value in row] for i,row in enumerate(crosses)]
        A=multiply(inv,rhs)
        def quad(b):
            return sum(p*q for p,q in zip(multiply([b],list(zip(*A)))[0],b))
        middle=quad([s+t for s,t in zip(u,v)])-quad(u)-quad(v)
        disc=middle**2-4*quad(u)*quad(v)
        assert any(v) and any(u) and disc > 0
        if extra:
            assert quad(v)
            unit=10**35
            n=isqrt(int(disc*unit**2))
            rad=Interval(Q(n,unit),Q(n+1,unit))
            for sign in (1,-1):
                t=(sign*rad-middle)*(1/(2*quad(v)))
                b=[s+t*h for s,h in zip(u,v)]
                a=multiply([b],list(zip(*A)))[0]
                yield a,k,b
    if extra:
        return
    for edge in range(3):
        b = direction(cross(tag_rows[edge-2],tag_rows[edge-1]))
        rhs = [[int(k==(i+2)%3)*sum(x*y for x,y in zip(b,row)) for k in range(3)]
               for i,row in enumerate(crosses)]
        A = multiply(inv,rhs)
        k = direction(cross(control_rows[edge],multiply([b],A)[0]))
        a = multiply([k],list(map(list,zip(*A))))[0]
        assert sum(x*y for x,y in zip(a,b)) == 0
        yield a,k,b


def main():
    records=json.loads((HERE/'duals.json').read_text())
    gates = [[[(interval(x),interval(y)) for x,y in row] for row in g] for g in encodings(PARAMS)]
    def ray(v):
        return [(interval(x),ZERO[1]) for x in v]
    roots=list(candidates())+list(candidates(extra=True))
    assert len(roots)==9
    for (_,k,b),(_,j,c) in combinations(roots,2):
        assert separate(ray(k),ray(j)) or separate(ray(b),ray(c))
    assert len(records)==3
    for i,(parts,dual) in enumerate(zip(candidates(),records)):
        P=projection([[(interval(x),ZERO[1]) for x in v] for v in parts])
        margin=ppt_certificate(gates,P,dual)
        print(f"Candidate {i+1}: strict dual margin {float(margin):.8f}")

    records=json.loads((HERE/'quadratic-duals.json').read_text())
    assert len(records)==6
    for i,((a,k,b),(sign,dual)) in enumerate(zip(candidates(extra=True),records,strict=True)):
        assert sign in (-1,1)
        parts=[[sign*x for x in a],k,[sign*x for x in b]]
        P=projection([[(interval(x),ZERO[1]) for x in row] for row in parts])
        margin=ppt_certificate(gates,P,dual)
        print(f"Quadratic candidate {i+1}: strict dual margin {float(margin):.8f}",flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    main()
