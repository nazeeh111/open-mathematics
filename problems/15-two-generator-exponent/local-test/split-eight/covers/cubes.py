"""All fiber unions and their admissible order-four orbit covers in the affine subgroup."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import json
from test import Covers,folder,bits,xor,I,mul,rank_two
from fourier import normal_table
from sylow import table,MUL
def lines(h):
    # The image projective line of the first standard basis vector.
    a=h&3;b=(h>>4)&3
    return 4 if not a else next(k for k in range(4) if MUL[a][k]==b)
class Cube:
    def __init__(self):
        self.c=c=Covers();self.G=G=c.G
        self.C=[i for i,(v,h) in enumerate(G) if (v&204)==0]
        assert len(self.C)==960
        self.fib={j:[i for i in self.C if lines(G[i][1])==j] for j in range(5)}
        assert all(len(a)==192 for a in self.fib.values())
        self.gl=[v for v in range(256) if rank_two(v)]
        self.inv={g:next(h for h in self.gl if table[g][h]==I) for g in self.gl}
        self.choices={};self.sets={}
        for mask in range(32):
            X={k for j in bits(mask) for k in self.fib[j]};self.sets[mask]=X
            self.choices[mask]=[q for q in self.C if q in c.bad4 and
               all(bool((mask>>lines(G[i][1]))&1)==bool((mask>>lines(mul(G[q],G[i])[1]))&1)
               for i in (a[0] for a in self.fib.values()))]
            assert self.choices[mask]
        basis={}
        for spec in json.loads((folder/'valid-basis.json').read_text()):
            v=c.eval(spec)
            while v and (p:=basis.get(v.bit_length())) is not None:v^=p
            assert v;basis[v.bit_length()]=v
        self.normal=normal_table(basis)
        self.bytes=[] # evaluate the fixed linear quotient map bytewise
        for i in range(0,3403,8):
            se=self.normal[i:i+8];self.bytes.append([xor(se[k] for k in bits(v)) for v in range(1<<len(se))])
        d=c.p[0]^c.p[c.ids[I,I]];self.target=self.red(c.tens(d,d))
    def red(self,x):return xor(row[k] for row,k in zip(self.bytes,x.to_bytes(426,'little')))
    @lru_cache(4096)
    def word(self,mask,q):
        c=self.c;xs=self.sets[mask];seen=set();orbs=[]
        for x in sorted(xs):
            if x not in seen:
                o=c.cycles(q,x);assert set(o)<=xs and len(set(o))==4
                orbs.append(o);seen.update(o)
        assert seen==xs
        return [o[k] for k in range(4) for o in orbs]
