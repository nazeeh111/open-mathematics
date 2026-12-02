"""Direct CRT indexing of normalized length-146 fold-swap orbits."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from golay_support import product, remainder, inverse, star
from even_factors import quotient, factors_squarefree
from folded_lift import lift, parity_pairs

P=73
K=(1<<P)+1
RADIX=511
UNITS=RADIX**4
ORBITS=(UNITS+1)//2


def rotate(bits,k):
    return remainder(bits<<(k%P),K)


def conjugate(bits):
    return (bits&1) | (star(bits>>1,72)<<1)


def table():
    factors=factors_squarefree((1<<P)-1)
    assert len(factors)==8 and all(f.bit_length()==10 for f in factors)
    representatives=[f for f in sorted(factors) if f<star(f,10)]
    assert len(representatives)==4
    rows=[]
    for f in representatives:
        cofactor=quotient(K,f)
        idempotent=product(cofactor,inverse(remainder(cofactor,f),f))
        def powers(base):
            a=1;out=[]
            while a not in out:
                out.append(a)
                a=remainder(product(a,base),f)
            return out
        for base in range(2,512):
            values=powers(base)
            if len(values)==RADIX:break
        assert len(set(values))==RADIX
        def entry(a):
            x=remainder(product(idempotent,values[a%RADIX]),K)
            return x^conjugate(x)
        row=[(rotate(entry(i),36),rotate(entry(-i),-36)) for i in range(RADIX)]
        rows.append(row)
    return rows


def fold_at(j,rows):
    d=iv=(1<<73)-1 # constant CRT component at z=1
    for row in rows:
        j,a=divmod(j+255,511);a-=255
        col,inv=row[a%511]
        d^=col;iv^=inv
    assert j==0 and remainder(product(d,iv),K)==1 and d==star(d,73)
    return d,iv


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('output',type=Path)
    args=cli.parse_args()
    rows=table()
    with args.output.open('w') as out:
        for row in rows:
            for d,iv in row:
                print(f'{d>>64:x} {d%2**64:x} {iv>>64:x} {iv%2**64:x}',file=out)
    for j in [0,1,255,256,511,512,ORBITS-1]:
        d,iv=fold_at(j,rows)
        peer,_=fold_at(-j,rows)
        assert rotate(iv,72)==peer
    fixed=lift(73,fold_at(0,rows)[0])
    print('units',UNITS,'nonunits',2**36-UNITS,'orbits',ORBITS,'fixed',str(fixed)[:90])
