"""Exhaust the receiver's reply rays for four rank-three first filters."""
from check_hollow_sections import (
    HERE, Q, interval, json, exact_case, product, adjoint, certify, csum, mul,
    hull_round, sqrt_enclosure, separate, conjugate, combinations,
)
from check_endpoint import inverse
from check_pair_nodes import add, scale


def rounded(matrix):
    return [[(hull_round(a),hull_round(b)) for a,b in row] for row in matrix]


def effect(x,y,sign):
    # P=x y^T/(y^T x), E=(lambda_+ I-P-P*)/(2||P||_F).
    a,b=csum(mul(u,v) for u,v in zip(x,y))
    denom=a*a+b*b
    inv=scale(inverse(denom),(a,-b))
    p=[[mul(inv,mul(u,v)) for v in y] for u in x]
    n=sqrt_enclosure(sum(a*a+b*b for row in p for a,b in row))
    assert n.lo>1
    star=adjoint(p)
    if sign:
        divisor=inverse(2*sqrt_enclosure(n*n-1))
        return rounded([[add((interval(Q(int(i==j),2)),interval(0)),
                  mul((interval(0),sign*divisor),add(p[i][j],scale(-1,star[i][j]))))
                  for j in range(4)] for i in range(4)])
    return rounded([[scale(inverse(2*n),add(((1+n)*int(i==j),interval(0)),
                    scale(-1,add(p[i][j],star[i][j])))) for j in range(4)] for i in range(4)])


def physical(boxes):
    assert len(boxes)==20
    for (x,y),(a,b) in combinations(boxes,2):
        assert separate(x,a) or separate(y,b)
    rays=[]
    for i,(a,b) in enumerate(boxes):
        x,y=list(map(conjugate,b)),list(map(conjugate,a))
        choices=[j for j,(u,v) in enumerate(boxes) if not separate(x,u) and not separate(y,v)]
        assert len(choices)==1
        if choices[0]==i:rays.append(a)
    return rays


def main():
    gates=exact_case((-3,1,-1,-2),(4,4,-4,3),Q(51164507,107033232))
    rel=[rounded(product(adjoint(gates[i]),gates[j])) for i in range(3) for j in range(3) if i!=j]
    formal=json.loads((HERE/'hollow_section_centers.json').read_text())['first']
    records=json.loads((HERE/'oblique_reply_centers.json').read_text())
    for name,group in records.items():
        verify_group(gates,rel,formal,group,name)


def verify_group(gates,rel,formal,records,name):
    assert len(records)==4
    selected=[]
    for rec in records:
        x,y=certify(rel,formal[rec['index']],Q(1,10**12))
        assert separate(x,list(map(conjugate,y)))
        for u,v in selected:
            assert separate(x,u) or separate(y,v)
            assert separate(x,list(map(conjugate,v))) or separate(y,list(map(conjugate,u)))
        selected.append((x,y))
        sign=rec.get("sign",0)
        assert sign in ((0,) if name=="real" else (-1,1))
        e=effect(x,y,sign)
        h=[rounded(product(product(gates[i],e),adjoint(gates[j])))
           for i in range(3) for j in range(3) if i!=j]
        boxes=[certify(h,r,Q(1,10**6)) for r in rec['roots']]
        rays=physical(boxes)
        if len(rays)==4:
            dots=[csum(mul(conjugate(a),b) for a,b in zip(u,v)) for u,v in combinations(rays,2)]
            assert any(any(z.lo>0 or z.hi<0 for z in dot) for dot in dots)
        else:
            assert len(rays)<4
        print(f"Pair {rec['index']}: {name} filter, 20 complex points, {len(rays)} physical rays fail completeness.",flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    main()
