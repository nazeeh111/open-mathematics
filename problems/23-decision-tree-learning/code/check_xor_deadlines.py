"""Check the convolution upper bound on exact uniform XOR certification."""
from fractions import Fraction
from functools import cache
from itertools import product

@cache
def success(labels, budget):
    if len(set(labels)) == 1:
        return Fraction(1)
    if budget == 0:
        return Fraction(0)
    def split(i):
        return sum(success(tuple(v for x,v in enumerate(labels) if (x>>i)&1 == bit),
                           budget-1) for bit in (0,1))/2
    return max(split(i) for i in range(len(labels).bit_length()-1))

def check():
    tables=list(product((0,1),repeat=4))
    checked=0
    for a,b in product(tables,repeat=2):
        joint=tuple(a[x&3]^b[x>>2] for x in range(16))
        for d in range(5):
            upper=sum((success(a,t)-(success(a,t-1) if t else 0))*success(b,d-t)
                      for t in range(d+1))
            assert success(joint,d)<=upper
            checked+=1
    print(checked, "function-pair/deadline comparisons passed")
if __name__=="__main__":
    check()
