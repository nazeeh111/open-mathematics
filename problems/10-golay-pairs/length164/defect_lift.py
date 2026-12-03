"""Lift a length-82 raw antipodal reversal difference at two unit components."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from even_factors import factors_squarefree,quotient
from golay_support import inverse,product,remainder,star
from signs_mod8 import classify
from fold_signs import character_solve,sign_equations
from search4p import recover,verify


def expand(v,steps):
    out=0
    while v:
        bit=v&-v
        out^=steps[bit.bit_length()-1]
        v^=bit
    return out


class LinearMap:
    def __init__(self,columns):
        self.pivots={}
        self.kernel=[]
        for i,c in enumerate(columns):
            value,label=self.reduce(c,1<<i)
            if value:self.pivots[value.bit_length()]=value,label
            else:self.kernel.append(label)

    def reduce(self,value,label=0):
        while value and value.bit_length() in self.pivots:
            v,l=self.pivots[value.bit_length()]
            value^=v
            label^=l
        return value,label


class FourthPowerSpace:
    def __init__(self,p,f):
        self.p=p
        self.length=2*p
        self.K=(1<<self.length)|1
        self.pow4=product(product(f,f),product(f,f))
        self.bits=[product(self.K,(1<<i)|(1<<(self.length-1-i))) for i in range(1,p)]
        self.modular=LinearMap([remainder(s,self.pow4) for s in self.bits])
        self.changes=[expand(w,self.bits) for w in self.modular.kernel]

    def base(self,d):
        a=1^(d&1)
        for i in range(self.p):
            a|=((1^(a>>i)^(d>>i))&1)<<(self.length-1-i)
        s=d^(a|(a<<self.length))
        v,choice=self.modular.reduce(remainder(s,self.pow4))
        if v:return None
        return s^expand(choice,self.bits)


class FoldCase:
    def __init__(self,p,f,g,e):
        self.p=p
        self.L=2*p
        self.K=(1<<self.L)|1
        self.mask=self.K-2
        self.Jn=(1<<(4*p))-1
        def tag(div):
            q=quotient(self.K,div)
            return product(q,inverse(remainder(q,div),div))
        self.dmask=tag(product(g,g))^(tag(5) if e==1 else 0)
        self.left=FourthPowerSpace(p,f)
        self.right=FourthPowerSpace(p,g)
        self.P=product(3 if e==1 else 5,self.left.pow4)
        self.Q=quotient(self.Jn,self.P)
        self.dx=self.left.changes;self.dy=self.right.changes
        self.dh=[quotient(v,self.P) for v in self.dx]
        self.dk=[quotient(v,self.Q) for v in self.dy]

    def fold(self,x):
        return (x^(x>>self.L))&self.mask

    def pairs(self,c):
        d=remainder(product(c,self.dmask),self.K)
        s=self.left.base(d)
        t=self.right.base(c^d)
        if s is None or t is None:
            return 'base-inconsistent',0,[]
        h=quotient(s,self.P);k=quotient(t,self.Q)
        base=product(h,k)^(s&t)
        cols=[self.fold(product(x,k)^(ds&t)) for x,ds in zip(self.dh,self.dx)]
        cols += [self.fold(product(h,y)^(s&dt)) for y,dt in zip(self.dk,self.dy)]
        eq=LinearMap(cols)
        v,label=eq.reduce(self.fold(base))
        dim=len(eq.kernel)
        if v:return 'inconsistent',dim,[]
        left=len(self.dx)
        low=(1<<left)-1
        def lift_word(a):
            return expand(a&low,self.dx),expand(a>>left,self.dy)
        ds,dt=lift_word(label)
        s^=ds;t^=dt
        changes=[lift_word(w) for w in eq.kernel]
        out=[]
        for i in range(1<<dim):
            if i:
                ds,dt=changes[(i&-i).bit_length()-1]
                s^=ds;t^=dt
            if product(quotient(s,self.P),quotient(t,self.Q))==s&t:
                assert product(s,t)==product(self.Jn,s&t)
                assert self.fold(s^t)==c
                out.append((s,t))
        return 'consistent',dim,out


def scan(p,indices):
    f,g=sorted(factors_squarefree((1<<p)-1))
    assert f==star(f,f.bit_length()) and g==star(g,g.bit_length())
    cases=[FoldCase(p,f,g,e) for e in (1,2)]
    counts=Counter()
    found=[]
    for seed in indices:
        c=seed|(star(seed,p)<<p)
        counts['defects']+=1
        if not remainder(c,f) or not remainder(c,g):
            counts['outside_unit_case']+=1
            continue
        for case in cases:
            st,dim,rows=case.pairs(c)
            counts[st]+=1
            if st=='consistent':counts['affine_assignments']+=1<<dim
            for s,t in rows:
                n=4*p;u=s&~t;v=s&t
                status,point=classify(n,s,t,18)
                if status=='unknown':
                    point=character_solve(sign_equations(n,u,v))
                    status='character' if point is None else 'signs'
                counts[status]+=1
                if status=='signs':
                    rows=recover([[(1-2*(point>>i&1)) if part>>i&1 else 0 for i in range(n)] for part in (u,v)])
                    verify(rows)
                    found.append(rows)
    return dict(counts=dict(sorted(counts.items())),witnesses=found)


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('pairs',type=int,help='number of mismatching mirror pairs (odd)')
    args=cli.parse_args()
    if args.pairs<1 or args.pairs%2==0:cli.error('positive odd integer required')
    masks=(sum(1<<j for j in js) for js in combinations(range(41),args.pairs))
    print(json.dumps(scan(41,masks)),flush=True)
