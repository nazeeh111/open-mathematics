"""Exact small controls for signed adjacency minors and reversal differences."""
from itertools import product
from triangle_drift import cycle_counts


def determinant(a):
    n=len(a)
    sign=den=1
    for i in range(n-1):
        pivot=next((j for j in range(i,n) if a[j][i]),None)
        if pivot is None:
            return 0
        if pivot!=i:
            a[i],a[pivot]=a[pivot],a[i]
            sign=-sign
        for j in range(i+1,n):
            for k in range(i+1,n):
                num=a[j][k]*a[i][i]-a[j][i]*a[i][k]
                assert num%den==0
                a[j][k]=num//den
        den=a[i][i]
    return sign*a[-1][-1]


def weight(rows, mask):
    vertices=[i for i in range(len(rows)) if mask>>i&1]
    return (-1)**(len(vertices)+1)*determinant(
        [[rows[i]>>j&1 for j in vertices] for i in vertices])


def rows_for(word):
    return [sum(1<<j for j,t in enumerate(word) if i!=j and ((i<j)==(s==t)))
            for i,s in enumerate(word)]


def main():
    for n in range(1,10):
        for word in product((0,1),repeat=n):
            expected=sum(a!=b for a,b in zip(word,word[1:]))//2
            assert weight(rows_for(word),(1<<n)-1)==expected
    print("signed words checked",sum(2**n for n in range(1,10)))
    word=(0,1,1,0,1,0,0,1,0)
    rows=rows_for(word)
    all_vertices=(1<<len(rows))-1
    w=[0]+[weight(rows,s) for s in range(1,all_vertices+1)]
    ordered=[1]*(all_vertices+1)
    for s in range(1,all_vertices+1):
        t=s
        while t:
            ordered[s]+=w[t]*ordered[s^t]
            t=(t-1)&s
    original=sum(cycle_counts(rows))
    for i in range(len(rows)):
        for j in range(i+1,len(rows)):
            flip=rows.copy()
            flip[i]^=1<<j
            flip[j]^=1<<i
            edge=(1<<i)|(1<<j)
            delta=sum((weight(flip,s)-w[s])*ordered[all_vertices^s]
                      for s in range(1,all_vertices+1) if s&edge==edge)
            assert sum(cycle_counts(flip))-original==delta
    print("all edge changes checked at order",len(rows))

if __name__=='__main__':
    main()
