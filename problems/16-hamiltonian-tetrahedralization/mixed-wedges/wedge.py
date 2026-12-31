"""Exact radial wedge tests against the independent project auditor.

Run python3 -B wedge.py [path/to/cactus-meshes]
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import sys

base=Path(__file__).resolve().parent.parent/'cactus-meshes'
sys.path.insert(0,str(Path(sys.argv[1]) if len(sys.argv)>1 else base))
from audit import Audit
from cactus import Chamber, attach, ends, extract, key, nodes, pairs, walk

assert __debug__
counts=Counter()
p,x,a,b=range(4)


def point(s,t,z):
    d=lcm(*(F(v).denominator for v in (s,t,z)))
    return tuple(int(d*v)for v in (s,t,1,z))


def check(P,K,path=False,cycle=False):
    hull=Audit({i:P[i]for i in sorted(nodes(K))})
    hull.mesh(K,path,cycle)
    counts["meshes"]+=1
    counts["pairs"]+=hull.pairs
    return hull


def data(code,straight):
    m=len(code)
    terms=m+(m==1 and straight)
    delta=F(1,32*terms*terms)
    P={p:(0,0,0,1),x:point(0,0,1)}
    end=1 if straight else F(3,4)
    L=[end*F(2*i-m,m)for i in range(m+1)]
    B=[(s,s*s-1)for s in L]
    green=[a]+list(range(4,3+m))+[b]
    for i,(s,t) in zip(green,B):
        P[i]=point(s,t,2)
    K=[]
    labels=[]
    eps=delta/16
    for j,(u,v) in enumerate(pairs(green)):
        case=code[j]
        if case=='-':
            K.append(key(p,x,u,v))
            labels.append((u,v,[],None))
            continue
        if m==1 and straight:
            assert case=='I'
            M=(F(0),-F(1))
        else:
            M=tuple((s+t)/2 for s,t in zip(B[j],B[j+1]))
        z=1+delta
        h=F(2)
        if case=='P':
            z,h=F(1),2-delta
        if case in ('X','S'):
            h=2+2*delta
        if case=='R':
            z=F(1)
        pos={'I':[F(1,2)],'A':[F(1)],'O':[1+delta/2],
             'T':[F(1,2),F(1),1+delta/2],'P':[F(1,2)],
             'X':[1+delta/2],'S':[F(1,2),1+delta/2],'R':[F(1,2)]}[case]
        if m==1 and straight:z=F(1)
        inner=[]
        for f in pos:
            if case=='X':weight=1+f
            elif case=='S':weight=2+(1+delta)*(f-1)
            else:weight=1+(h-1)*f/z-eps*f*(z-f)
            inner.append(len(P))
            P[len(P)]=point(M[0]*f,M[1]*f,weight)
        c=None
        if case!='R':
            c=len(P)
            P[c]=point(M[0]*z,M[1]*z,h)
        labels.append((u,v,inner,c))
        chain=[x]+inner+([] if c is None else [c])
        K.extend(key(p,y,z,i) for y,z in pairs(chain) for i in (u,v))
        if c is None:K.append(key(p,inner[-1],u,v))
    n=len(P)
    P[n]=point(0,1,2)
    host=[key(p,x,n,s)for s in (a,b)]
    return P,K,labels,host


def returns(labels):
    u,v,I,c=labels
    assert I and c is not None
    seq=[x]+I+[c]
    out=[key(p,u,v,c)]+[key(s,t,u,v)for s,t in pairs(seq)[::-1]]
    walk(out)
    return ends(out,key(p,u,v),key(x,u,v))


def side_rows(labels):
    H,V=[],[]
    for u,v,I,c in labels:
        if not I:
            H.append(key(p,u,v))
            V.append(key(x,u,v))
            continue
        G=[x]+I+[c]
        H.extend([key(p,u,c),key(p,c,v)])
        V.extend(key(u,i,j)for i,j in pairs(G))
        V.extend(key(v,i,j)for i,j in pairs(G)[::-1])
    return H,V


def traverse(labels):
    if len(labels)==1:
        counts["single"]+=1
        return returns(labels[0])
    u,v=labels[0][:2]
    if labels[0][2]:
        counts["first"]+=1
        tip,M=u,returns(labels[0])
        H,V=side_rows(labels[1:])
    elif labels[1][2]:
        counts["second"]+=1
        tip,M=v,returns(labels[1])
        H,V=side_rows(labels[2:])
    else:
        counts["bare"]+=1
        tip,M=u,[]
        H,V=side_rows(labels[1:])
    out=[key(tip,*f)for f in H[::-1]]+M+[key(tip,*f)for f in V]
    if tip==v:out=[key(tip,p,a,b)]+out+[key(tip,x,a,b)]
    walk(out)
    return ends(out,key(p,a,b),key(x,a,b))


def body(code,straight):
    P,K,parts,host=data(code,straight)
    full=check(P,K+host)
    check(P,K)
    assert not any({a,b}<=f for f in full.facets)
    core=[]
    extras=[]
    for i,(u,v,inner,c) in enumerate(parts):
        cofacial=any({u,v}<=f for f in full.facets)
        assert cofacial==(code[i] in '-PXSR'),(code,i)
        if cofacial:
            core.append((u,v,[],None))
            if code[i] in 'PSR':
                extras.append((key(x,u,v),[key(x,u,v,inner[0])]))
                if code[i]=='P':
                    extras.append((key(inner[0],u,v),[key(inner[0],u,v,c)]))
            if code[i] in 'XS':
                t=inner[-1]
                cells=[key(p,t,u,v),key(p,t,u,c),key(p,t,c,v)]
                check(P,cells)
                I,=extract(cells)[2].values()
                extras.append((key(p,u,v),Chamber(P,I,counts)))
        else:
            core.append((u,v,inner,c))
    path=traverse(core)
    f,g=key(p,a,b),key(x,a,b)
    tail=[] if straight else [key(p,x,a,b)]
    check(P,path+tail,path=True,cycle=not straight)
    for face,addition in extras:
        path=attach(P,path,False,face,addition,counts,(f,g))
        ends(path,f,g)
        check(P,path+tail,path=True,cycle=not straight)
    assert nodes(path)==nodes(K)
    assert len(path)<=2*len(nodes(K))-8
    if straight:counts["straight"]+=1
    else:check(P,path+tail+host)
    counts["wedges"]+=1
    return len(P),len(K),len(path)


def test():
    for code in ('I','A','O','T'):
        body(code,False)
    body('I',True)
    for straight in (False,True):
        for i,j in product('-IAOTPXSR',repeat=2):
            code=i+j
            try:
                body(code,straight)
            except AssertionError:
                print("failure",code,straight,flush=True)
                raise
        for code in ('PXSR','OIA','T-I','-T-','SOT','X-T','-PAO','IOTASRPX'):
            print(code,"straight"if straight else "short",body(code,straight),flush=True)
    print(dict(counts))


if __name__=='__main__':test()
