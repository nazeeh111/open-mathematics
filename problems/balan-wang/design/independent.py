"""A reference implementation for bw-direction-v1. Pure integer Gram positivity.
This checker recomputes each basis separately on the column side. No code imports
from the proposer or primary checker. Use it for a slower independent replay.
"""
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys


def is_positive(rows,a,b):
    m=len(rows)
    # Construct b² sum r r' / ||r||² - a² I by accumulating common denominators.
    mat=[[-a*a if i==j else 0 for j in range(m)] for i in range(m)]
    common=1
    for row in rows:
        q=sum(z*z for z in row)
        mat=[[q*mat[i][j]+b*b*common*row[i]*row[j] for j in range(m)] for i in range(m)]
        common*=q
    # Eliminate with positive row rescalings. Breaking symmetry by such rescaling
    # preserves all leading minor signs and is only used after forming the Gramian.
    for k in range(m):
        p=mat[k][k]
        if p<=0:
            return False
        for i in range(k+1,m):
            v=mat[i][k]
            vals=[p*mat[i][j]-v*mat[k][j] for j in range(k+1,m)]
            divisor=gcd(*vals)
            if not divisor:
                return False
            mat[i][k+1:]=[z//divisor for z in vals]
    return True


def replay(file):
    data=json.loads(Path(file).read_text())
    if data.get('format')!='bw-direction-v1':
        raise ValueError('invalid format')
    rows=data['rows']
    n=len(rows)
    m=(n+1)//2
    lo,hi,d=(data[k] for k in ('lo','hi','den'))
    if not (n==2*m-1 and m>=2 and type(rows) is list and
            all(type(r) is list and len(r)==m and all(type(x) is int for x in r)
                and any(r) for r in rows) and
            all(type(z) is int for z in (lo,hi,d)) and d>0 and 0<lo<hi):
        raise ValueError('invalid data')
    found=False
    for number,indices in enumerate(combinations(range(n),m),1):
        basis=[rows[i] for i in indices]
        if not is_positive(basis,lo,d):
            raise ArithmeticError(f'lower bound fails at {indices}')
        if data['witness']==list(indices) and all(type(z) is int for z in data['witness']):
            found=not is_positive(basis,hi,d)
    if not found:
        raise ArithmeticError('unverified upper bound')
    print(file,number,'bases independently verified',flush=True)


if __name__=='__main__':
    if len(sys.argv)<2:
        raise SystemExit('usage: python independent.py certificate.json ...')
    for candidate in sys.argv[1:]:
        replay(candidate)
