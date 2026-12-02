"""Unsigned occupancy obstruction to binary outputs from ternary paraunitary products."""
from itertools import product
from collections import Counter
from fractions import Fraction

# Craigen, Gibson & Koukouvinos, Table 2, weight 17 (positive = 1).
SEEDS = [
    ('1-10-00011101','1010--010--1-'),
    ('1-00110---00-1','1-0-00--00-01-'),
    ('1-1-010-011011','100100---1000-'),
    ('1-101000-01011','100111--01-00-'),
    ('1000110---01-1','1010100011-01-'),
    ('101-0000010-111','101-01001001---'),
    ('101-110-0001001','101-010110--00-'),
    ('10100-1-0111-01','10000111-00-00-'),
    ('1001101-000100--10001','1001100-00000001-000-'),
    ('101101-000-10000000001','101000-0110-010000-00-'),
]

def decode(word):
    return {i:1 if c=='1' else -1 for i,c in enumerate(word) if c!='0'}

def norm(a):
    c=Counter()
    for i,v in a.items():
        for j,w in a.items():c[i-j]+=v*w
    return c

def difference(a,b):
    c=Counter(a)
    c.subtract(b)
    return {i:v for i,v in c.items() if v}

def obstruction(u,v,delta,limit=200):
    # Numerator of the Laurent generating function for the first outer support.
    numerator=difference({-i:1 for i in u},{delta-i:1 for i in v})
    determinant=difference(norm(u),norm(v))
    assert determinant and numerator
    den=difference(determinant,{i+1:k for i,k in determinant.items()})
    m=min(den)
    if min(numerator)<m:return 'negative exponent'
    coefficients=[]
    for t in range(limit):
        total=numerator.get(m+t,0)-sum(value*coefficients[t-(k-m)] for k,value in den.items() if 0<k-m<=t)
        q=Fraction(total,den[m])
        if q not in (0,1):return t
        coefficients.append(int(q))
    return None


def product_control():
    # A signed three-site progression and a disjoint two-site row have weight 5.
    # Their sum and difference form a conjoint pair of weight 10.
    u={0:1,3:1,6:-1,1:1,7:1}
    v={0:1,3:1,6:-1,1:-1,7:-1}
    def convolution(a,b):
        result=Counter()
        for i,x in a.items():
            for j,y in b.items():result[i+j]+=x*y
        return result
    for n,e,f in ((10,{2:1},{7:1}),(20,{2:1,12:1},{7:1,17:-1})):
        x=convolution(u,e)
        x.subtract(convolution({-i:c for i,c in v.items()},f))
        y=convolution(v,e)
        y.update(convolution({-i:c for i,c in u.items()},f))
        assert all(set(row)==set(range(n)) and all(abs(c)==1 for c in row.values()) for row in (x,y))
        combined=norm(x)
        combined.update(norm(y))
        assert combined[0]==2*n and all(combined[i]==0 for i in combined if i)
        print('verified weight-ten product at length',n)

def run():
    product_control()
    total=0
    for k, rows in enumerate(SEEDS,1):
        a,b=map(decode,rows)
        ca,cb=norm(a),norm(b)
        assert ca[0]+cb[0]==17
        assert all(ca[i]+cb[i]==0 for i in (ca.keys()|cb.keys())-{0}),(k,rows)
        failures=[]
        flags=[]
        for swap,reverse_a,reverse_b in product((0,1),repeat=3):
            x,y=(b,a) if swap else (a,b)
            u={max(x)-i if reverse_a else i:1 for i in x}
            v={max(y)-i if reverse_b else i:1 for i in y}
            diff=max(v)-max(u)
            for delta in range(min(0,diff),max(0,diff)+1):
                witness=obstruction(u,v,delta)
                total+=1
                if witness is None:failures.append((swap,reverse_a,reverse_b,delta))
                else:flags.append(witness)
        print(k,len(flags),max((v for v in flags if isinstance(v,int)),default=-1),failures)
    print('total',total)
if __name__=='__main__':run()
