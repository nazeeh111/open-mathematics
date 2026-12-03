"""Construct polynomial probes on every nonzero rational fibre of the family."""
import ast
from fractions import Fraction
from math import lcm
from functools import reduce

from laurent import HERE,load
from paired_space import insert


def kernel_vector(rows, n):
    basis = {}
    for row in rows:
        insert(row,basis)
    free = sorted(set(range(n))-set(basis))
    if not free:
        return None
    vec = [Fraction(i==free[0]) for i in range(n)]
    for i in reversed(sorted(basis)):
        vec[i] = -sum(y*vec[j] for j,y in basis[i].items() if j!=i)
    scale = lcm(*(x.denominator for x in vec))
    return [int(scale*x) for x in vec]


def equations(forms, degree):
    size = (degree+1)*16
    for f in forms:
        for n in range(-1,degree+2):
            row = [0]*size
            for e,v in f.items():
                if 0<=n-e<=degree:
                    row[16*(n-e):16*(n-e+1)] = v
            yield row


def trimmed(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def poly_gcd(a,b):
    a,b=trimmed(list(map(Fraction,a))),trimmed(list(map(Fraction,b)))
    while b:
        while len(a)>=len(b):
            c,k=a[-1]/b[-1],len(a)-len(b)
            for i,x in enumerate(b):
                a[k+i] -= c*x
            trimmed(a)
        a,b=b,a
    return [x/a[-1] for x in a] if a else []


def rank_cap(f, bound):
    # Each entry has exponents in [-1,1]. After multiplication by t, a
    # size-d minor is a polynomial of degree at most 2d.
    for t in range(1,2*(bound+1)+2):
        v = [sum(x[i]*t**(e+1) for e,x in f.items()) for i in range(16)]
        b = {}
        for j in range(0,16,4):
            insert(v[j:j+4],b)
        if len(b)>bound:
            return False
    return True


def main():
    terms = load()
    lines = (HERE.parent/'factor-dictionary.txt').read_text().splitlines()
    for axis in (1,2):
        start = lines.index('Mode '+str(axis+1))+1
        blocks = [set(ast.literal_eval(l[l.index('['):])) for l in lines[start:start+8]]
        covered = set.union(*blocks)
        assert len(covered)==32 and all(len(b)==4 for b in blocks)
        forms=[t[axis] for t in terms]
        assert all(rank_cap(f,1 if i+1 in covered else 2) for i,f in enumerate(forms))
        for block in blocks:
            outside = [f for i,f in enumerate(forms) if i+1 not in block]
            for d in range(5):
                v = kernel_vector(equations(outside,d),16*(d+1))
                if v:
                    break
            assert v
            assert all(sum(a*b for a,b in zip(v,row))==0 for row in equations(outside,d))
            polys = [v[j::16] for j in range(16)]
            # A common power of t is harmless at nonzero specializations.
            divisor = reduce(poly_gcd,polys,[])
            assert divisor and not any(divisor[:-1]), divisor
            probe = {j:tuple(v[j*16:(j+1)*16]) for j in range(d+1)}
            assert rank_cap(probe,1)
            print('Mode',axis+1,'slots',sorted(block),'probe degree',d)
        for name,endpoint in [('zero',min),('infinity',max)]:
            basis = {}
            for f in forms:
                insert(f[endpoint(f)],basis)
            print('Mode',axis+1,name,'endpoint dictionary dimension',len(basis))


if __name__=='__main__':
    main()
