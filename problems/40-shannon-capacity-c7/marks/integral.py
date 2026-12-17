#!/usr/bin/env python3
"""Clear every denominator in the stationary construction.

The small interval proof in flow.py suffices for the inequalities. Here
we also solve the equations over Q, compute the integer multiplier in
the paper and verify each exact subdivision. No large words are built.
"""
from collections import Counter
from hashlib import sha256
from math import gcd, lcm
import json

from flow import (inputs,prepare,HERE,TYPES,ALL,UNIT,DEN,G,check,run)


def quotient(n,d):
    q,r=divmod(n,d)
    check(r==0,'nonintegral count')
    return q


def exact_row(parts,total):
    # m*v / (n*total) for each group, with v a vector.
    pieces=[entry for _,row in parts for entry in row]
    den=lcm(*(n for m,v,n in pieces))
    coeff=[m*(den//n) for m,v,n in pieces]
    nums=[sum(a*v[i] for a,(m,v,n) in zip(coeff,pieces,strict=True))
          for i in range(1,19)]
    den*=total
    shared=gcd(den,*nums)
    return den//shared,[a//shared for a in nums]


def solve(rec,box,plan):
    base={s:exact_row(rec['parts'][s],v)
          for s,v in zip(ALL,rec['values'],strict=True)}
    # Unknowns are alpha_s divided by the denominator of their row.
    # Dynamically scale each equation by the preceding pivot. The last
    # column is the unmarked contribution with that unknown fixed at one.
    keys=sorted(TYPES,key=lambda s:base[s][0])
    mat=[]
    for t in keys:
        j=TYPES.index(t)
        mat.append([(base[s][0] if t==s else 0)-base[s][1][j] for s in keys]
                   +[base[()][1][j]])
    last=1
    for i,row in enumerate(mat):
        pivot=row[i]
        check(pivot!=0,'singular elimination')
        for b in mat[i+1:]:
            factor=b[i]
            for k in range(i+1,len(row)):
                b[k]=quotient(pivot*b[k]-factor*row[k],last)
            b[i]=0
        last=pivot
    z={():abs(last)}
    for i in reversed(range(len(mat))):
        row=mat[i]
        z[keys[i]]=quotient(row[-1]*z[()]-sum(row[j]*z[keys[j]] for j in
                              range(i+1,len(mat))),row[i])
    check(min(z.values())>0,'nonpositive solution')
    for i,t in enumerate(TYPES):
        check(z[t]*base[t][0]==sum(z[s]*base[s][1][i] for s in ALL),'balance')
    counts={s:z[s]*base[s][0] for s in ALL}
    common=gcd(*counts.values())
    a={s:v//common for s,v in counts.items()}
    top=sum(a.values())
    for s,lo,hi in zip(ALL,box['low'],box['high'],strict=True):
        check(lo*a[()]<=UNIT*a[s]<=hi*a[()],'box membership')
    for i,s in enumerate(ALL):
        sub=DEN*a[()] if not s else plan['x'][i-1]*(a[s[0],0]+a[s[0],1])
        exact=10**35*(rec['values'][i]*DEN*top-G*sub)//(G*sub)
        check(exact==box['margins'][i],'gain precision')
    return a


def cost(n,weights):
    """Smallest positive d making n*d*w/sum(weights) integral for all w."""
    total=sum(weights)
    check(total>0 and n>=0,'split')
    return total//gcd(total,n*gcd(*weights))


def realize(rec,a):
    total=sum(a.values())
    # Choose second widths. For size m the group count is the selected
    # number of occurrences divided by m, including before splitting Q.
    choices={}
    labels=10
    for s,w in zip(ALL,rec['values'],strict=True):
        sig=(s,) if s else ()
        vals=[(rec['U'][sig][0]//G**3,1,sig,None)]
        for (t,k),(v,m,row) in rec['secondary'].items():
            if s==t:vals.append((v,m,k,row))
        check(sum(t[0] for t in vals)==w,'choice weights')
        choices[s]=[(a[s]*v,m*w,key,row) for v,m,key,row in vals]
        labels+=len(vals)
    d1=lcm(*(v//gcd(u,v) for vals in choices.values() for u,v,_,_ in vals))
    groups=[]
    for s,vals in choices.items():
        for num,div,key,row in vals:
            groups.append((s,quotient(num*d1,div),key,row))
    d2=lcm(*(cost(n,row) for s,n,k,row in groups if row))
    sig=Counter()
    for s,n,k,row in groups:
        if row is None:
            sig[k]+=n*d2
            continue
        m=len(row)-1
        labels+=sum(bool(v) for v in row)
        for j,value in enumerate(row):
            count=quotient(value*n*d2,sum(row))
            sig[s,(k,1)]+=j*count
            sig[s,(k,0)]+=(m-j)*count
    check(sum(sig.values())==total*d1*d2,'signature sum')
    for s in ALL:
        check(sum(x for t,x in sig.items() if (t[0] if t else ())==s)==a[s]*d1*d2,
              'type multiplicities')
    # Select the pair of block indices together with the right signature.
    # In each such multinomial verify divisibility by a gcd test, then pool.
    right=rec['products']
    r=[sum(v[0] for v in group.values()) for group in right]
    d3=1
    for s,n in sig.items():
        terms=[rec['left'][i][s]*v[0] for i,j in rec['indices'] if s in rec['left'][i]
               for v in right[j].values() if v[0]]
        check(sum(terms)==rec['U'][s][0],'full local expansion')
        labels+=len(terms)
        d3=lcm(d3,cost(n,terms))
    blocks=Counter()
    for s,n in sig.items():
        for i,j in rec['indices']:
            u=rec['left'][i].get(s,0)
            blocks[j]+=quotient(d3*n*u*r[j],rec['U'][s][0])
    check(sum(blocks.values())==total*d1*d2*d3,'block totals')
    requests=Counter()
    for j,n in blocks.items():
        for seq,v in right[j].items():
            times=quotient(n*v[0],r[j])
            if times:
                for mark in seq:requests[mark]+=times
    options=rec['instructions']
    d4=lcm(*(cost(n,[v for v,row in options[k]]) for k,n in requests.items()))
    demand=Counter()
    for k,n in requests.items():
        weights=options[k]
        labels+=len(weights)
        for v,row in weights:
            count=quotient(n*d4*v,sum(m for m,_ in weights))
            for h in row:demand[h]+=count
    multiplier=d1*d2*d3*d4
    check(all(demand[s]==a[s]*multiplier for s in TYPES),'parent counts')
    return total*multiplier,labels,(d1,d2,d3,d4)


def fingerprint(n):
    # Big integers are constructed locally. Encode positive decimal in
    # chunks so the global decimal input limit can remain enabled.
    v=[]
    while n:
        n,r=divmod(n,10**1000)
        v.append(str(r).zfill(1000))
    b=''.join(reversed(v)).lstrip('0').encode()
    return len(b),sha256(b).hexdigest()


def confirm(rec,box,plan):
    a=solve(rec,box,plan)
    count,labels,stages=realize(rec,a)
    result=[(w.bit_length(),*fingerprint(w)) for w in (sum(a.values()),count,count*10**500)]
    for name,info in zip(['probability denominator','common multiple','leaf main count'],result):
        print(name,'bits, digits, SHA-256',*info,flush=True)
    print('multinomial alternatives',labels,'multiplier bit lengths',
          [v.bit_length() for v in stages],flush=True)
    check(result[0][0]==119783 and labels==61839 and result[1][1:]==
          (38803,'0ca55529df7e25b100724d782354a35a8c59013ce89e866a2369a28a5736b779'),
          'divisibility fingerprint')
    return result


if __name__=='__main__':
    doc=inputs()
    plan=json.loads((HERE/'allocation.json').read_bytes())
    record={}
    box=run(doc,prepare(doc,True),plan,record=record)
    check(box==json.loads((HERE/'result.json').read_bytes()),'certificate')
    confirm(record,box,plan)
