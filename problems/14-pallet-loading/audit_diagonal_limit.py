"""Directly enumerate odd-line arrays with prescribed dimensions, test a pattern attaining equality."""
from itertools import product
from collections import Counter

def signed(M):
    Y,X=len(M),len(M[0])
    col=[0]*X
    s=0
    for row in M:
        h=0
        for i,m in enumerate(row):
            if m:
                s+=1 if h==col[i] else -1
                h^=1
                col[i]^=1
        assert h
    assert all(col)
    return s


def check(p,q,e,exhaustive=False):
    X,Y=2*p+1+e,2*q+1+e
    target=2*(2*p*q+(int(p%2==q%2==1) if e else 2-p-q-int(p%2!=q%2)))+1+e
    def prefix(i,j):
        if not i or not j:return 0
        if i==X or j==Y:return (j if i==X else i)%2
        return (1+(i+j+int(not e and p%2==q%2==1))//2)%2
    M=[[sum(prefix(i+dx,j+dy) for dx in range(2) for dy in range(2))%2
             for i in range(X)] for j in range(Y)]
    assert signed(M)==target
    def g(i,j):
        return (prefix(i,j)+(i+j)//2)%2
    edges=[]
    for i,j in product(range(X),range(Y)):
        edges.extend([((i,j),(i+1,j+1)),((i+1,j),(i,j+1))])
    assert sum(int(g(*a)!=g(*b)) for a,b in edges)==X*Y-target
    groups=Counter()
    for a,b in edges:
        aa,bb=[int(x in (0,X))+int(y in (0,Y)) for x,y in [a,b]]
        groups[tuple(sorted([aa,bb])),int(g(*a)!=g(*b))]+=1
    assert groups[(1,1),0]==4 and groups[(1,1),1]==groups[(0,0),1]==0
    if exhaustive:
        hist=Counter()
        for u in range(1<<((X-1)*(Y-1))):
            rows=[]
            for i in range(Y-1):
                row=[(u>>k)&1 for k in range(X-1)]
                row.append(1-sum(row)%2)
                rows.append(row)
                u>>=X-1
            rows.append([1-sum(col)%2 for col in zip(*rows)])
            hist[signed(rows)]+=1
        assert max(hist)==target
        print((X,Y),'arrays',hist.total(),'maximum',target,'equality',hist[target])


for p,q,e in product(range(1,11),range(1,11),range(2)):
    check(p,q,e,(2*p+e)*(2*q+e)<=16)
print('PASS 200 extremizers')
