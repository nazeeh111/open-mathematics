"""Check the one-row scalar interpolation by symbolic modular reduction.
Ring Q[c,a,z,u], with c=cos(3 pi/8), z one interpolation node,
u one shifted node. The row parameter a is an indeterminate.
"""
from fractions import Fraction as F
from functools import lru_cache

# Each tuple holds exponents of c,a,z,u, in this order.
class Poly(dict):
    def __add__(self,b):
        r=Poly(self)
        for t,w in poly(b).items():
            r[t]=r.get(t,F(0))+w
            if not r[t]:del r[t]
        return r
    __radd__=__add__
    def __neg__(self):return Poly({k:-x for k,x in self.items()})
    def __sub__(self,b):return self+(-poly(b))
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        r=Poly()
        for t,w in self.items():
            for k,x in poly(b).items():
                m=tuple(i+j for i,j in zip(t,k))
                for y,z in reduce_term(m).items():
                    r[y]=r.get(y,F(0))+w*x*z
                    if not r[y]:del r[y]
        return r
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        r=poly(1)
        for _ in range(n):r=r*self
        return r
def poly(t):
    if isinstance(t,Poly):return t
    return Poly({(0,0,0,0):F(t)}) if t else Poly()
@lru_cache(None)
def reduce_term(k):
    i,j,l,m=k
    r=reduce_term
    if m>=2: # u^2=2(1-2c^2)zu-z^2+1/2
        return (2*r((i,j,l+1,m-1))-4*r((i+2,j,l+1,m-1))
                 -r((i,j,l+2,m-2))+F(1,2)*r((i,j,l,m-2)))
    if l>=2: # z^2=2(3c-4c^3)az-a^2+c^2
        return (6*r((i+1,j+1,l-1,m))-8*r((i+3,j+1,l-1,m))
                -r((i,j+2,l-2,m))+r((i+2,j,l-2,m)))
    if i>=4:return r((i-2,j,l,m))-F(1,8)*r((i-4,j,l,m))
    return Poly({k:F(1)})
def main():
    if not __debug__:raise RuntimeError('assertions required')
    c,a,z,u=(reduce_term(tuple(int(i==k) for i in range(4))) for k in range(4))
    d=1-2*c**2;C=3*c-4*c**3;x=2*d*c;eta=2*d-1
    v=2*d*z-u
    b=8*c*(a+x);e=4*eta*a**2+8*c*a-2*d
    def D(y):return (y+d)*(y**2+2*C*a*y+a**2-c**2)
    def P(y):return (y**2-c**2)*(4*y**2+b*y+e)
    assert not (8*c**4-8*c**2+1)
    assert not (z*z-2*C*a*z+a*a-c*c)
    assert not (u*v-z*z+d*d)
    assert not (P(u)*D(v)*D(z)+P(v)*D(u)*D(z)-P(z)*D(u)*D(v))
    assert not (P(1)*(a+C)-2*D(1)*(a+C-4*c*c*(a-c)))
    assert not ((b-8*C*a)*(1+d)+8*C*(a-c))
    print('The one-row scalar identity, transmission and coefficient vanish after exact reduction.')
if __name__=='__main__':main()
