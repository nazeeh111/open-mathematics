"""Project the remaining target components to the A5 Steinberg blocks."""
from itertools import product
from functools import lru_cache
import json
from test import Covers,I,folder,bits,xor
from fourier import normal_table
from sylow import table,MUL

def main():
    c=Covers();basis={}
    for s in json.loads((folder/'valid-basis.json').read_text()):
        x=c.eval(s)
        while x and (r:=basis.get(x.bit_length())) is not None:x^=r
        assert x;basis[x.bit_length()]=x
    normal=normal_table(basis)
    @lru_cache(None)
    def red(A,h):
        d=c.p[c.ids[0,h]]^c.p[c.ids[A,h]];return xor(normal[i] for i in bits(c.tens(d,d)))
    S=[s for s in range(256) if (MUL[s&3][s>>6]^MUL[s>>2&3][s>>4&3])==1]
    odd=[s for s in S if table[s][s]!=I]
    assert len(odd)==44
    powers=[I]
    for _ in range(4):powers.append(table[powers[-1]][22])
    roots=[1]
    for _ in range(14):
        v=roots[-1]<<1;roots.append(v^19 if v&16 else v)
    status=json.loads((folder/'fourier-result.json').read_text())
    states=[]
    for x,y,l in product(range(5),range(5),range(3)):
        h=powers[x];A=table[powers[y]][[I,130,195][l]]
        whole=red(A,h)
        L=xor(red(table[s][A],table[s][h]) for s in odd)
        R=xor(red(A,table[h][t]) for t in odd)
        LR=xor(red(table[s][A],table[table[s][h]][t]) for s in odd for t in odd)
        states.append((x,y,l,(whole^L^R^LR,L^LR,R^LR,LR)))
    for b,c0,e,surv in status:
        if not surv:continue
        comps=[[0]*4 for j in range(4)]
        for x,y,l,blocks in states:
            r=roots[(-3*(b*x+c0*y)-5*e*l)%15]
            for j,u in enumerate(blocks):
                for k in bits(r):comps[j][k]^=u
        print((b,c0,e),'target component nonzero (principal/principal, Steinberg/principal, principal/Steinberg, Steinberg/Steinberg):',
              *(any(t) for t in comps),flush=True)
if __name__=='__main__':main()
