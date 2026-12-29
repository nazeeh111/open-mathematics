"""Regression for the consistency range in Section 7.

A cyclic list shows why the extra-exclusion bound 4^(s-2) starts
at s=2. Three forbidden labels can also leave more than two values.
"""
from fractions import Fraction as F

def extend_basis(basis,row):
    c=list(row)
    for i,b in basis:
        if c[i]:
            a=c[i]
            c=[(x-a*y)%5 for x,y in zip(c,b)]
    if not any(c): return basis
    k=next(i for i,v in enumerate(c) if v)
    inv=pow(c[k],-1,5)
    return basis+[(k,[(v*inv)%5 for v in c])]

def rank(rows):
    b=[]
    for v in rows: b=extend_basis(b,v)
    return len(b)

def maximum_labels(rows):
    n=len(rows[0])
    maxima=[0]*(n+1)
    def visit(j,basis,t):
        r=len(basis)
        if r==n: return
        maxima[r]=max(maxima[r],t)
        for k in range(j,len(rows)): visit(k+1,extend_basis(basis,rows[k]),t+1)
    visit(0,[],0)
    maxima[n]=len(rows)
    return maxima

# Boundary case s = 1. Original two bases and one extra.
units=[tuple(int(i==j) for j in range(7)) for i in range(7)]
second=[tuple(int(j in (i,(i+1)%7)) for j in range(7)) for i in range(7)]
forms=units+second+[(1,)*7]
assert rank(second)==7 and rank(forms[1:])==7
maxima=maximum_labels(forms)
assert maxima == [0, 1, 3, 5, 7, 9, 11, 15]
print('strict cyclic example maxima by rank', maxima)
# Forbid 1 at the first label, zero at the others. x=0 satisfies all
# outside equalities and is allowed on the first label.


def dot(a,b):
    return sum(i*j for i,j in zip(a,b))%5

zero=(0,)*7
offsets=[1]+[0]*(len(forms)-1)
assert dot(forms[0],zero)!=offsets[0]
assert all(dot(v,zero)==c for v,c in zip(forms[1:],offsets[1:]))
print('s=1 allowed consistent count', 5**(7-rank(forms[1:])), 'invalid extrapolation', F(1,4))

# Without the extra label. Fix x_2=...=x_7=1.
M14=forms[:-1]
assert rank(M14)==7 and len([v for v in M14 if not v[0]])==11
last=[x for x in range(5) if all(dot(v,(x,)+(1,)*6) for v in M14)]
assert last==[1,2,3]
print('cyclic 14-label last-coordinate choices', last)
