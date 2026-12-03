"""Bound support sizes of target slice subspaces using three output bases."""
import subprocess
import sys
from mixed_pool import ROOT, SEEDS, PRIME, bases, load


def row_coordinates(basis, rows):
    """Express every row in the given basis modulo PRIME."""
    n=len(basis)
    work=[r.copy()+[int(j==i) for j in range(n)] for i,r in enumerate(basis)]
    for i in range(n):
        pivot=next(j for j in range(i,n) if work[j][i]%PRIME)
        work[i],work[pivot]=work[pivot],work[i]
        inv=pow(work[i][i],-1,PRIME)
        work[i]=[x*inv%PRIME for x in work[i]]
        for j in range(n):
            if j!=i:
                work[j]=[(x-work[j][i]*y)%PRIME for x,y in zip(work[j],work[i])]
    inverse=[r[n:] for r in work]
    return [[sum(x*y for x,y in zip(row,col))%PRIME for col in zip(*inverse)] for row in rows]


def support_bounds(outputs, executable):
    # With no basis tight, all three meet a rank-r set in at most r-1 slots.
    maximum=[max(0,3*(r-1)) for r in range(17)]
    for group in bases(outputs):
        base=[list(outputs[i]) for i in group]
        coords=row_coordinates(base,outputs)
        assert all(coords[idx]==[int(i==j) for j in range(16)] for i,idx in enumerate(group))
        counts=[0]*(1<<16)
        for row in coords:
            counts[sum(1<<i for i,x in enumerate(row) if x)]+=1
        for i in range(16):
            bit=1<<i
            for m in range(1<<16):
                if m&bit:
                    counts[m]+=counts[m^bit]
        for m,count in enumerate(counts):
            r=m.bit_count()
            maximum[r]=max(maximum[r],count)
    raw=' '.join(str(x) for row in outputs for x in row)
    low=list(map(int,subprocess.check_output([executable],input=raw,text=True).split()))
    assert low==[0,1,2,4,8]
    for r in range(5):
        maximum[r]=min(maximum[r],max(low[:r+1]))
    return [48-maximum[16-t] for t in range(17)]


if __name__=='__main__':
    for name in SEEDS:
        outputs=[forms[2] for forms,scale in load(ROOT/name)]
        w=support_bounds(outputs,sys.argv[1])
        print(name,'lower bounds for selected slots by slice dimension',w)
        two=[min(w[j]+w[i-j] for j in range(i+1)) for i in range(17)]
        assert two[13]>=44 and two[14]>=45
        print('two-source bounds',two)
