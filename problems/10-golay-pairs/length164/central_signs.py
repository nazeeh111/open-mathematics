"""Recover and solve every half-row pair in the two-sided branch at 4p."""
import argparse
from collections import Counter
from itertools import product as cartesian
import json
from pathlib import Path
import subprocess
from central_count import divisible_rows
from central_control import mirror_base_flips, pal_base_flips, regular_half_pairs
from even_factors import factors_squarefree, gcd, quotient
from golay_support import product, star
from signs_mod8 import classify


def run(p,binary):
    width=2*p; J=(1<<width)-1
    f,g=factors_squarefree((1<<p)-1)
    all_pairs=set()
    for i,j in cartesian(range(3),repeat=2):
        U=1
        for v in [f]*i+[g]*j:U=product(U,v)
        Q=quotient(J,U)
        a,da=divisible_rows(U,*mirror_base_flips(Q))
        b,db=divisible_rows(Q,*pal_base_flips(U.bit_length()))
        job=' '.join(map(str,[width,len(da),len(db),*(format(v,'x') for v in (a,b,*da,*db))]))
        result=subprocess.run([str(binary.resolve()),'--emit'],input=job+'\n',
                              text=True,capture_output=True,check=True)
        for line in result.stdout.splitlines():
            A,B=(int(x,16) for x in line.split())
            assert A^star(A,width)==J and B==star(B,width) and 1&A&B
            assert product(A,B)==product(J,A&B)
            if gcd(A,J)==U:
                assert (A,B) not in all_pairs
                all_pairs.add((A,B))
    report=[]
    for A,B in sorted(all_pairs):
        S=A|(A<<width);T=B|((J^B)<<width)
        assert product(S,T)==product((1<<(2*width))-1,S&T)
        status,*details=classify(2*width,S,T,20)
        report.append(dict(A=hex(A),B=hex(B),sign=status,details=details))
    expected={17:552,41:2097460}[p]
    assert regular_half_pairs(p)+len(report)==expected
    return dict(p=p,count=len(report),counts=dict(Counter(r['sign'] for r in report)),rows=report)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('p',type=int,choices=[17,41])
    cli.add_argument('binary',type=Path)
    a=cli.parse_args()
    print(json.dumps(run(a.p,a.binary),separators=(',',':')))
