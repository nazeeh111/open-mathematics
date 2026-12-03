"""Count the still possible masks for the only remaining reflection axis at 164."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from even_factors import factors_squarefree
from golay_support import product, remainder


def count_affine(base, steps, modulus):
    cols={}
    for step in steps:
        v=remainder(step,modulus)
        while v and v.bit_length() in cols:
            v ^= cols[v.bit_length()]
        if v:
            cols[v.bit_length()]=v
    v=remainder(base,modulus)
    while v and v.bit_length() in cols:
        v ^= cols[v.bit_length()]
    return 0 if v else 1 << (len(steps)-len(cols))


if __name__=='__main__':
    j=(1<<82)-1
    k=(1<<82)+1
    phi=(1<<41)-1
    f,g=factors_squarefree(phi)
    initial=product(k,1+(1<<81))^(j<<82)
    steps=[product(k,(1<<i)+(1<<(81-i))) for i in range(1,41)]
    maskmods=[product(j,f),product(j,g),product(j,phi)]
    a,b,both=[count_affine(initial,steps,M) for M in maskmods]
    print(a,b,both,a+b-both)
