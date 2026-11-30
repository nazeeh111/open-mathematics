"""Exact order-375 Fourier test on the target modulo a lawful even subspace."""
from pathlib import Path
from itertools import product
from test import Covers,I,folder,xor,bits
from sylow import table
import json
def normal_table(basis):
    normal=[];free=[]
    for i in range(3403):
        if i+1 in basis:normal.append(xor(normal[j] for j in bits(basis[i+1]^(1<<i))))
        else:normal.append(1<<len(free));free.append(i)
    return normal
def main():
    c=Covers();specs=json.loads((folder/'valid-basis.json').read_text());basis={}
    for s in specs:
        x=c.eval(s)
        while x and (v:=basis.get(x.bit_length())) is not None:x^=v
        assert x;basis[x.bit_length()]=x
    normal=normal_table(basis);remain=3403-len(basis);assert remain==168
    def red(x):return xor(normal[i] for i in bits(x))
    # Powers of a primitive element of GF(16), polynomial X^4+X+1.
    roots=[1]
    for j in range(1,15):
        x=roots[-1]<<1;roots.append(x^19 if x&16 else x)
    assert len(set(roots))==15
    hp=[I]
    for j in range(4):hp.append(table[hp[-1]][22])
    assert table[hp[-1]][22]==I
    orb=[]
    for i,j,k,l in product(range(5),range(5),range(5),range(3)):
        h=table[hp[i]][hp[j]];A=table[table[hp[i]][hp[k]]][[I,130,195][l]]
        d=c.p[c.ids[0,h]]^c.p[c.ids[A,h]]
        orb.append(((i,j,k,l),red(c.tens(d,d))))
    result={}
    for b,c0,e in product(range(5),range(5),range(3)):
        planes=[0]*4
        for (i,j,k,l),v in orb:
            r=roots[(-3*((b+c0)*i+b*j+c0*k)-5*e*l)%15]
            for a in bits(r):planes[a]^=v
        result[b,c0,e]=any(planes)
    units=[1,2,4,7,8,11,13,14]
    seen=set();print('residual dimension',remain,'surviving characters',sum(result.values()),'of',len(result))
    for key in result:
        if key in seen:continue
        b,c0,e=key
        orbit={(u*b%5,u*c0%5,u*e%3) for u in units};seen|=orbit
        keep=sorted(k for k in orbit if result[k])
        print('character',key,'surviving',len(keep),'of',len(orbit),keep)
    (folder/'fourier-result.json').write_text(json.dumps([[*k,int(v)] for k,v in result.items()],separators=(',',':'))+'\n')
if __name__=='__main__':main()
