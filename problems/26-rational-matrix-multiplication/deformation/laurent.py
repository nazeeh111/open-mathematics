"""Exact Laurent arithmetic for Appendix A of Li, Wang and Hu (arXiv:2607.15069v2)."""
import re
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def polynomial(s):
    parts = re.findall(r'[+-]?(?:\d*t|\d+)',s)
    assert ''.join(parts)==s
    coefficients = defaultdict(int)
    for part in parts:
        if part.endswith('t'):
            c = part[:-1]
            coefficients[1] += int(c+'1') if c in ('','+','-') else int(c)
        else:
            coefficients[0] += int(part)
    return coefficients


def parse(s):
    if '/' not in s:
        return polynomial(s)
    sign,numer,denom = re.fullmatch(r'(-?)\(([^()]+)\)/\(([^()]+)\)',s).groups()
    ((degree,scale),) = polynomial(denom).items()
    return {i-degree:Fraction(-a if sign else a,scale) for i,a in polynomial(numer).items()}


def load():
    matrices = []
    for line in (HERE/'curve.txt').read_text().splitlines():
        parts = [parse(s) for s in line.split()]
        assert len(parts)==16
        blocks = {e:tuple(int(8*p.get(e,0)) for p in parts) for e in (-1,0,1)}
        assert all(Fraction(blocks[e][i],8)==coef for i,p in enumerate(parts) for e,coef in p.items())
        matrices.append({e:v for e,v in blocks.items() if any(v)})
    assert len(matrices)==144
    return [matrices[i:i+3] for i in range(0,144,3)]


def expand(terms):
    result = defaultdict(lambda: [0]*4096)
    for a,b,c in terms:
        for i,j,k in product(a,b,c):
            out = result[i+j+k]
            for x,u in enumerate(a[i]):
                if u:
                    for y,v in enumerate(b[j]):
                        if v:
                            for z,w in enumerate(c[k]):
                                out[256*x+16*y+z] += u*v*w
    return result


def main():
    terms = load()
    coeff = expand(terms)
    for e,out in coeff.items():
        for p,n in enumerate(out):
            x,y,z = p//256,p//16%16,p%16
            truth = e==0 and x%4==y//4 and y%4==z//4 and z%4==x//4
            assert n==512*truth,(p,e,n)
    print('Verified all 4096 coefficients identically; Laurent degrees', sorted(coeff))
    for r,t in enumerate(terms,1):
        factors = [[i for i in f] for f in t]
        monomials = [g for g in product(*factors) if sum(g)==0]
        if len(monomials)!=1:print('slot',r,factors,'constant monomials',len(monomials))
    return terms


if __name__=='__main__':
    main()
