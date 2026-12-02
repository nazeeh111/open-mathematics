"""Count all normalized half-row partners in the two-sided central branch."""
import argparse
import itertools
import json
from pathlib import Path
import subprocess
from central_control import pal_base_flips, mirror_base_flips
from count164 import factors_squarefree
from even_factors import quotient
from golay_support import product


def divisible_rows(divisor, base, flips):
    return product(divisor, base), [product(divisor, bit) for bit in flips]


def run(p, binary):
    J = (1 << (2*p)) - 1
    f, g = factors_squarefree((1 << p) - 1)
    def divisor(i, j):
        d = 1
        for factor in [f]*i + [g]*j:
            d = product(d, factor)
        return d
    jobs = []
    for i,j in itertools.product(range(3),repeat=2):
        U=divisor(i,j)
        Q=quotient(J,U)
        b,db=divisible_rows(Q,*pal_base_flips(U.bit_length()))
        for x in range(1+(i<2)):
            for y in range(1+(j<2)):
                D=divisor(i+x,j+y)
                a,da=divisible_rows(D,*mirror_base_flips(quotient(J,D)))
                data=[2*p,len(da),len(db),*(format(v,'x') for v in (a,b,*da,*db))]
                jobs.append(((i,j),(-1)**(x+y),len(da),' '.join(map(str,data))))
    result=subprocess.run([str(binary.resolve())],input='\n'.join(v[3] for v in jobs)+'\n',
                          text=True,capture_output=True,check=True)
    rows={}
    for (key,sign,dim,_),out in zip(jobs,result.stdout.splitlines(),strict=True):
        a,b=map(int,out.split())
        rows[key]=rows.get(key,0)+sign*((a<<64)+b-(1<<dim))
    assert all(n>=0 for n in rows.values())
    if p==17: assert sum(rows.values())==552
    return {'p':p,'normalized_half_pairs_with_B_different_from_J':sum(rows.values()),
            'by_exact_gcd_exponents':{f'{i},{j}':n for (i,j),n in rows.items()}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('p',type=int,choices=(17,41))
    parser.add_argument('binary',type=Path)
    args=parser.parse_args()
    print(json.dumps(run(args.p,args.binary),indent=2))
