"""Necessary linear equations on a section of W -> h^T W for a point stratum."""
from fractions import Fraction
from project import basis,perp
from audit_regroup import evaluations


def solution(rows, size):
    pivots = {}
    for row in rows:
        v = {i:Fraction(x) for i,x in row.items() if x}
        while v:
            i = min(v)
            if i==size:
                return None
            value = v[i]
            if i not in pivots:
                pivots[i] = {j:x/value for j,x in v.items()}
                break
            for j,x in pivots[i].items():
                value2 = v.get(j,0)-value*x
                if value2:
                    v[j]=value2
                else:
                    v.pop(j,None)
    x = [Fraction(0)]*size+[-1]
    for i,row in sorted(pivots.items(),reverse=True):
        x[i] = -sum(v*x[j] for j,v in row.items() if j!=i)
    return x[:size]


def section(gs,required,h):
    e=basis(v for g,d in zip(gs,required) if d==len(g) for v in g)
    rows=[]
    for i in range(4):
        for j in range(4):
            row={4*(4*k+i)+j:h[k] for k in range(5)}
            row[80]=int(i==j)
            rows.append(row)
    saturated={e}
    for g,d in zip(gs,required):
        if not d:
            continue
        s=basis(g+e)
        inside=len(e)+len(g)-len(s)
        if d==inside+len(basis(evaluations(s,h)))-len(e):
            saturated.add(s)
    for s in saturated:
        for n in perp(s,20):
            for y in basis(evaluations(s,h)):
                rows.append({4*i+j:v*w for i,v in enumerate(n) if v
                             for j,w in enumerate(y) if w})
    x=solution(rows,80)
    if x is None:
        return None
    return basis(x[j::4] for j in range(4))
