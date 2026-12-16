"""Direct Laurent polynomial check of the twelve transition identities.

This verifier uses symmetric difference of explicit sets of exponent pairs.
Variables T and R are independent. No specialization of the gap is used.
"""
from dataclasses import dataclass

if not __debug__:
    raise RuntimeError('verification requires assertions')

ROWS = """
0102102000000000 0102102001021020
2020020200000000 2020020220200202
1122000010200000 1122000001020000
2222000002020000 2222000020200000
0220220002002000 0220220000200200
2004220020000200 2004220000042000
2302120002000020 2302120021021220
3120120010000002 3120120021201202
2040202020002000 4040204000400040
0202010200020002 0204020202000200
0202020402000200 0102020200020002
1020202000200020 1010102010001000
"""

@dataclass(frozen=True)
class Poly:
    terms: frozenset
    def __add__(self,other):
        return Poly(self.terms ^ other.terms)
    def __mul__(self,other):
        s=set()
        for a,b in self.terms:
            for c,d in other.terms:
                s.symmetric_difference_update(((a+c,b+d),))
        return Poly(frozenset(s))
    def __pow__(self,k):
        assert len(self.terms)==1
        return Poly(frozenset((i*k,j*k) for i,j in self.terms))

zero=Poly(frozenset())
one=Poly(frozenset({(0,0)}))
T=Poly(frozenset({(1,0)}))
R=Poly(frozenset({(0,1)}))

def plus(*args):
    return [sum(row,zero) for row in zip(*args,strict=True)]

def scale(s,a):
    return [s*b for b in a]

def times_t(a):
    return [a[3]*T]+a[:3]

def inv_t(a):
    return a[1:]+[a[0]*T**-1]

def K(a):
    return plus(times_t(a),inv_t(a))

def H(a):
    return plus(a,K(a))

def E(a,kind,reverse=False):
    masks = ['1100','0011','1011' if reverse else '1110']
    return [s if b=='1' else zero for s,b in zip(a,masks[kind],strict=True)]

def blocks(u):
    return [u[j:j+4] for j in range(0,16,4)]

def states(vec,kind):
    p,q,a,b=blocks(vec)
    f,g=plus(p,H(q)),plus(q,H(p))
    u,v=E(f,kind),E(g,kind,True)
    dp,dq=K(K(p)),K(K(q))
    # p_{r+1} and q_{r-1} in terms of p_r,q_r,a_{r-1},b_{r-1}.
    pp=plus(u,H(v),K(p),H(q),a)
    qm=plus(H(u),v,K(q),H(p),dq,b)
    return p+qm+a+b, pp+q+plus(a,dp)+plus(b,dq)

def dot(row,v):
    return sum((x*y for x,y in zip(row,v,strict=True)),zero)

def vector(data):
    table=[zero,one,T,one+T,T**2]
    out=[table[int(z)] for z in data]
    assert len(out)==16
    return out

def check():
    rows=[tuple(vector(v) for v in line.split()) for line in ROWS.strip().splitlines()]
    assert len(rows)==12
    speeds=[0]*8+[1]*2+[-1]*2
    # Multipliers of the closure equations after multiplication by 1+T.
    u=R**2
    c=[(one+T+T**2)*u*(one+T),
       u*T**2*(one+T),
       u*T**3*(one+u),
       one+T*u,
       u*T**2*(one+T*u),
       u*(one+T**2*u),
       u*T**3*(one+u)+u*(one+T),
       u*T*(one+T**2*u),
       R*T*(one+T*u),
       T*(one+T*u),
       u*(one+T**3*u),
       R*(one+T**3*u)]
    for j in range(16):
        e=[zero]*16
        e[j]=one
        start,end=states(e,2)
        start=sum((inv_t(a) for a in blocks(start)),[])
        even,odd=states(e,0),states(e,1)
        closure=zero
        for (left,right),d,m in zip(rows,speeds,c,strict=True):
            assert dot(left,even[1])==dot(right,even[0])
            assert dot(right,odd[1])==T**d*dot(left,odd[0])
            closure += m*dot(left,plus(start,scale(R**d,end)))
        p,q,_,_=blocks(e)
        f=plus(p,H(q))
        assert closure==T*(one+T)*(one+T**2*R**4)*f[3],(j,closure)
    print('Transition entries checked',2*12*16)
    print('Closure entries checked',16)

if __name__=='__main__':
    check()
