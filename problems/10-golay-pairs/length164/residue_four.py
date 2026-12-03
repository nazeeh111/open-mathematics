"""Exact affine missing-residue mirror spaces at n164, with f/g divisibility."""
from pathlib import Path
from collections import Counter
import json

N=164
F,G=0x17ce7d,0x1b4e5b


def product(a,b):
    out=0
    while b:
        if b&1:out^=a
        a<<=1;b>>=1
    return out


def remainder(a,b):
    while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a


def generate(empty,left,right):
    # Fixed mirror pairs and all remaining freely colored pairs.
    fixed=0;steps=[]
    for j in range(N//2):
        k=N-1-j
        if j%4==empty:fixed|=1<<k
        elif k%4==empty:fixed|=1<<j
        elif j==0:fixed|=1
        else:
            fixed|=1<<j;steps.append((1<<j)|(1<<k))
    if empty==0:return None,len(steps)
    modulus=1
    for _ in range(left):modulus=product(modulus,F)
    for _ in range(right):modulus=product(modulus,G)
    cols=[remainder(x,modulus) for x in steps];target=remainder(fixed,modulus)
    pivots={};free=[]
    for col,delta in zip(cols,steps):
        while col:
            bit=(col&-col).bit_length()-1
            if bit not in pivots:pivots[bit]=(col,delta);break
            old,change=pivots[bit];col^=old;delta^=change
        if not col:free.append(delta)
    while target:
        bit=(target&-target).bit_length()-1
        if bit not in pivots:return None,len(steps)
        old,change=pivots[bit];target^=old;fixed^=change
    assert fixed&1 and not remainder(fixed,modulus)
    assert all(not(fixed>>j&1) for j in range(empty,N,4))
    assert fixed^int(f'{fixed:0164b}'[::-1],2)==(1<<N)-1
    assert all(not remainder(d,modulus) for d in free)
    return (fixed,free),len(steps)


if __name__=='__main__':
    report=[]
    for empty in range(4):
        for i in range(4):
            solution,variables=generate(empty,i,3-i)
            row=dict(empty=empty,f=i,g=3-i,initial_variables=variables,consistent=solution is not None)
            if solution is not None:
                a,ds=solution
                row.update(dimension=len(ds),assignments=1<<len(ds),base=hex(a),steps=list(map(hex,ds)))
            report.append(row)
            print(json.dumps({k:v for k,v in row.items() if k not in ('base','steps')}),flush=True)
    output=Path(__file__).resolve().parent/'.run/residue_four.spaces.json'
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(report,indent=2)+'\n')
