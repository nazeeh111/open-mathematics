"""Verify all splits for P=256 at length 111 with H3 and character margins."""
from collections import Counter
from itertools import product
from pathlib import Path

E=Path(__file__).resolve().parents[1]/'evidence'
S=((-5,-5,11),(-13,5,9))
C=((1,1,-1),(-1,-1,3))


def require(x):
    if not x:
        raise ValueError("incomplete or inconsistent order-three transcript")


def count(side):
    # Ordinary trivariate coefficient extraction on twelve individual columns.
    rows=list(product((-3,-1,1,3),repeat=3))
    col={s:[(x,y,sum(abs(i)==3 for i in (x,y,z))) for x,y,z in rows if x+y+z==s]
         for s in (-3,3)}
    require(len(col[3])==len(col[-3])==10)
    ways=Counter({(0,0,0):1})
    x,y,z=((a-b)//3 for a,b in zip(S[side],C[side]))
    require(x+y+z==0)
    for j in range(12):
        acc=Counter()
        for (a,b,m),num in ways.items():
            for u,v,k in col[3*(-1)**(j+side)]:
                if max(abs(a+u-x),abs(b+v-y))<=3*(11-j) and m+k<=16:
                    acc[a+u,b+v,m+k]+=num
        ways=acc
    return [ways[x,y,k] for k in range(17)]


def expected():
    n=count(0)
    require(n==count(1) and n[:2]==[0,0] and all(i%6==0 for i in n))
    records=[]
    for k in range(6):
        for side in (0,1):
            right=n[18-k]//6 if k>=2 else 0
            records.append((f'sparse-{k}-{side}',
                f'split {side} {k} left {n[k]} right {right} hits 0 solutions 0\n'))
    for k in range(6,13):
        a=min(k,18-k)
        records.append((f'direct-{k}',f'visits {n[a]} {n[a]//6} {n[18-a]} hits 0 probes 0\n'))
    for k in range(2,10):
        lines=''.join(f'k {j} counts {n[j]} {n[j]//6} matched 0\n'
                      for j in ((k,18-k) if k<9 else (k,)))
        if k==9:lines+='intersection 0\n'
        records.append((f'integer-{k}',lines))
    return n,records


def verify():
    n,records=expected()
    raw=''.join(name+'\n'+s for name,s in records)
    require((E/'paley256.txt').read_text()==raw)
    print("power 256:",len(records),"jobs, recorded packed comparisons cover",sum(n)//6,"rotation classes")
    return records


def replay(cache):
    for name,result in verify():
        task=name.split('-')
        k=int(task[1])
        data=None
        if task[0]=='sparse':
            cmd=[cache.compile('sparse'),task[2],k]
        elif task[0]=='direct':
            a,b=(0,1) if k<=9 else (1,0)
            data=E/('paley-input-'+str(a)+'.txt')
            require(tuple(map(int,data.read_text().split()))==S[a]+S[b]+C[a]+C[b])
            cmd=[cache.compile('find111'),min(k,18-k),17]
        else:
            cmd=[cache.compile('paley256'),k]
        cache.job('paley-'+name,cmd,stdin=data,out=result.encode())


if __name__=='__main__':
    verify()
