"""Exact certificate checker for the seven-measurement, rank-four extremum.

This verifier imports only the local arithmetic, polynomial and sign routines.
No numerical optimizer, transcendental evaluation or floating point arithmetic
is used. All indices are zero-based.
"""
import argparse
import itertools
import json
from pathlib import Path
import patterns
from exact import Interval, SCALE, check_pd, det, dot, interval, need, solve, transpose
from equilibrium import contract

BASES=patterns.B
INDEX={s:j for j,s in enumerate(BASES)}
FREE=[j for j,s in enumerate(BASES) if len(set(s)&set(BASES[0]))<=2]
CASES=Path(__file__).resolve().parent/'certificates'


def valid_indices(xs,n,size):
    return (type(xs) is list and len(xs)==size and
            all(type(v) is int and 0<=v<n for v in xs) and len(set(xs))==size)


def square(n):
    return [[0]*n for _ in range(n)]


def shifted_gram(x,b,t,u):
    z=transpose([x[i] for i in b])
    return [[dot(v,w)-(t*t if i==j else 0)+u[i]*u[j] for j,w in enumerate(z)]
            for i,v in enumerate(z)]


def signed_ratio(p,idx,j,k):
    b=list(BASES[idx])
    b[k]=j
    new=INDEX[tuple(sorted(b))]
    sign=(-1)**sum(b[l]>b[r] for l in range(4) for r in range(l+1,4))
    return new,sign*p[new]/p[idx]


def plucker(p):
    """Tangent rows and contrasts, largest pairing first in each relation."""
    out=[]
    for h in itertools.combinations(range(7),2):
        for four in itertools.combinations(sorted(set(range(7))-set(h)),4):
            a=four[0]
            pair=[]
            for c in four[1:]:
                i=INDEX[tuple(sorted(h+(a,c)))]
                j=INDEX[tuple(sorted(h+tuple(set(four)-{a,c})))]
                pair.append((abs(p[i]*p[j]),i,j))
            pair.sort(key=lambda v:v[0].lo,reverse=True)
            (d,i,j),(e,k,l),(f,r,s)=pair
            need(d.lo>max(e.hi,f.hi),'pairing order')
            # The determinant identity makes d=e+f. The interval needs to contain it.
            need((d-e-f).lo<=0<=(d-e-f).hi,'Plucker identity')
            row=[0]*35
            contrast=[0]*35
            row[i]=row[j]=1
            row[k]=row[l]=-e/d
            row[r]=row[s]=-f/d
            contrast[k]=contrast[l]=1
            contrast[r]=contrast[s]=-1
            out.append((row,contrast))
    need(len(out)==105,'relation count')
    return out


def objective(active,x,t,u,v,p):
    d=[sum(v[k][s.index(i)]*v[k][s.index(i)] for k,s in enumerate(active) if i in s)
       for i in range(7)]
    need(all(interval(z).lo>0 for z in d),'uncovered row')
    r=[[dot(a,b) for b in transpose(u)] for a in transpose(u)]
    check_pd(r)
    g=[0]*35
    gram=square(35)
    for s,w,left in zip(active,u,v,strict=True):
        idx=INDEX[s]
        z=solve(r,w)
        for j in range(7):
            if j in s:
                continue
            test=d[j]*dot(x[j],z)
            for k in range(4):
                new,q=signed_ratio(p,idx,j,k)
                c=test*left[k]*q
                need(c.lo>0,'nonpositive exchange multiplier')
                need(abs(q).hi<=50*t.lo,'exchange too large')
                factor=interval(1)/5 if abs(q).hi<=32*t.lo else interval(3)/16
                g[new]+=c
                g[idx]-=c
                for a,sa in [(idx,-1),(new,1)]:
                    for b,sb in [(idx,-1),(new,1)]:
                        gram[a][b]+=sa*sb*c*factor
    return g,gram


def complete(g,gram,relations,record):
    pivots=record['pivots']
    hints=record['multipliers']
    need(valid_indices(pivots,105,22),'pivot support')
    need(type(hints) is list and len(hints)==105 and all(type(a) is int for a in hints),
         'multiplier format')
    # Fix 83 multipliers, solve exactly at the true equilibrium for the other 22.
    # Interval elimination encloses that solution and certifies nonsingularity.
    alpha=[Interval(z,z) for z in hints]
    rhs=[g[j]-sum(alpha[i]*row[j] for i,(row,_) in enumerate(relations)
                  if i not in pivots) for j in FREE]
    mat=[[relations[i][0][j] for i in pivots] for j in FREE]
    for i,y in zip(pivots,solve(mat,rhs),strict=True):
        alpha[i]=y
    for j in range(35):
        error=g[j]-sum(a*row[j] for a,(row,_) in zip(alpha,relations,strict=True))
        need(error.lo<=0<=error.hi,'gradient enclosure')
    for a,(_,y) in zip(alpha,relations,strict=True):
        if a.lo>=0:
            continue
        # Replace a negative part by a conservative rational upper bound.
        cost=Interval(a.lo,a.lo)/8
        for i in range(35):
            if y[i]:
                for j in range(35):
                    if y[j]:
                        gram[i][j]+=cost*y[i]*y[j]
    check_pd([row[1:] for row in gram[1:]])


def check_case(record):
    need(record['format']=='bw-four-v1','format')
    labels=record['blocks']
    need(type(labels) is list and valid_indices(labels,35,len(labels)) and labels,'blocks')
    active=[BASES[i] for i in labels]
    x,t,u,v,b=contract(active,record['center'])
    need(t.lo>0 and all(x[i][i].sign() for i in range(4)),'gauge')
    p=[det([x[i] for i in s]) for s in BASES]
    signs=tuple(z.sign() for z in p)
    for i in range(7):
        v0=sum(v[k][s.index(i)]*v[k][s.index(i)] for k,s in enumerate(active) if i in s)
        err=b[i]-t*v0
        need(err.lo<=0<=err.hi,'stationarity consistency')
    for s in BASES:
        z=u[active.index(s)] if s in active else [0]*4
        if s in active:
            need(dot(z,z).lo>0,'empty test')
        check_pd(shifted_gram(x,s,t,z))
    g,gram=objective(active,x,t,u,v,p)
    complete(g,gram,plucker(p),record)
    return t,patterns.complement(signs)


# Exact claims appearing in the table, active set and rounded illustration.
TABLE=[
    (12,7,152702372370), (84,7,135252734162), (168,8,152909367364),
    (84,7,123622027657), (84,8,159710746094), (84,8,147980117979),
    (84,9,184524815563), (168,8,136718089824), (28,9,168718108239),
    (56,7,119155364470), (56,9,157031289173)]
ROUNDED=[-100000000, -15716358,98757258, 39597660,-11735976,91073005,
         17813438,-37261095,-54522258,72949404,
         12435028,30525801,54789150,76887545,
         49815983,58370637,-57325787,28722652,
         28192111,17078037,-28786493,-89915979]


def check_display(k,r,t,size):
    count,active,p=TABLE[k]
    need(size==count and len(r['blocks'])==active,'class table counts')
    need(p*SCALE<=t.lo*10**12 and t.hi*10**12<(p+1)*SCALE,'class table score')
    if k==6:
        need(sorted(r['blocks'])==[2,5,8,12,13,17,20,24,28],'winning block indices')
        for z,u in zip(r['center'][:22],ROUNDED,strict=True):
            need(2*(abs(z*10**8-u*SCALE)+10**28)<SCALE,'displayed directions')


def run(folder):
    uncovered=patterns.candidates()
    need(len(uncovered)==908,'normalized candidate count')
    results=[]
    for k in range(11):
        r=json.loads((folder/f'class-{k:02}.json').read_text())
        t,z=check_case(r)
        group=set(patterns.normalforms(z))
        need(group and group<=uncovered,'overlap or missing class')
        check_display(k,r,t,len(group))
        uncovered-=group
        results.append(t)
        print(k,len(group),decimal(t.lo),decimal(t.hi),flush=True)
    need(not uncovered,'uncovered sign class')
    best=results[6]
    need(all(b.hi<best.lo for i,b in enumerate(results) if i!=6),'best class')
    need(18452481556396*SCALE<best.lo*10**14 and best.hi*10**14<18452481556397*SCALE,
         'reported bracket')
    print('All sign classes covered. The unique winning orbit is class 6.')


def decimal(a):
    return str(a//SCALE)+'.'+str(a%SCALE).zfill(60)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--folder',type=Path,default=CASES)
    run(p.parse_args().folder)
