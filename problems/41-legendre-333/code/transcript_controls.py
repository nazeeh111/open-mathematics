"""Adversarial controls on the two length-111 computation ledgers."""
from copy import deepcopy
import inversion
import power


def refused(f, arg):
    try:
        f(arg)
    except ValueError as e:
        if str(e)!='altered transcript':raise
        return
    raise RuntimeError('accepted a modified ledger')


def change(line,i,amount):
    x=line.split()
    x[i]=str(int(x[i])+amount)
    return ' '.join(x)


def verify():
    p=power.read()
    q=inversion.read()
    a=deepcopy(p)
    for _,jobs,lines in a:
        lines[:]=[' '.join(z.split()[:3]+['0','0','0'])for z in lines if z.startswith('test ')]
    refused(power.ledger,a)
    a=deepcopy(p)
    lines,j=next((l,j)for m,k,l in a for j,x in enumerate(l)if j and
                 x.startswith('row ')and l[j-1].startswith('row '))
    lines[j]=lines[j-1]
    refused(power.ledger,a)
    a=deepcopy(p)
    lines,j=next((l,j)for m,k,l in a for j,x in enumerate(l)if x.startswith('test '))
    lines[j]=change(lines[j],2,1)
    refused(power.ledger,a)
    def inv(x):
        inversion.verify(data=x)
    a={k:[change(x,4,-int(x.split()[4]))for x in v]for k,v in q.items()}
    refused(inv,a)
    a=deepcopy(q)
    l=a['164565 5456654563352']
    j=next(i for i,x in enumerate(l)if x.startswith('split 2 '))
    l[j]=change(l[j],4,-1)
    refused(inv,a)
    a=deepcopy(q)
    l=a[sorted(a)[0]]
    l[0]=change(l[0],2,1)
    refused(inv,a)
    print('all six modified spectral and reflection transcripts rejected')


if __name__=='__main__':verify()
