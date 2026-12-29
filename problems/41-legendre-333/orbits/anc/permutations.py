"""Regenerate the row sums and test the four permutations at sign level.

Use --full for all 21 ranges, --part 0 3 for selected ranges. Without
either flag, regenerate the nine-entry lists and test range zero.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
from functools import cache
import json

from data import project,energy,corr,encode,run,trig
from rotations import inputs

if not __debug__:raise RuntimeError("Enable assertions.")


def col(a,j):
    return tuple(a[(37*t+75*j)%111]for t in range(3))


@cache
def options(q):
    return tuple(x for x in product([-1,1],repeat=9) if project(x,3)==q)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def stationary(a,i):
    first=1<<i
    groups=Counter()
    # At period dividing three the counts of each history and its
    # rotations must be equal. Check by the three pairwise intersections.
    def common(x,y):
        return sum(a==b==1 for a,b in zip(x,y))
    for p,q,r in product(*(options(col(a,first*16**k))for k in range(3))):
        if common(p,q)==common(p,r)==common(q,r):
            groups[tuple(3*(x+y+z)for x,y,z in zip(p,q,r))]+=1
    return groups


def pair(a,b):
    out=Counter()
    for p,i in a.items():
        for q,j in b.items():
            out[add(p,q)]+=i*j
    return out


def profiles(a):
    A,B,C,D=[stationary(a,i)for i in range(4)]
    assert [sum(x.values())for x in (A,B,C,D)]==[81,81,2511,2025]
    center=Counter(z for z in options(col(a,0))if z[0]==z[1]==-1)
    assert len(center)==3
    base=pair(pair(A,B),center)
    assert len(base)==300 and sum(base.values())==19683
    left={(1,)*9:1944}
    right={(3,)*9:3888}
    choices=[pair(C,right),pair(left,D),pair(left,right)]
    groups=[]
    for pool in choices:
        small=Counter()
        for y,m in pool.items():
            for x,n in base.items():
                z=add(x,y)
                if energy(z)<=585:small[z]+=m*n
        groups.append(small)
    assert [sum(z.values())for z in groups]==[115061347584,47213486712,137862881280]
    assert len(set().union(*groups))==10428
    return groups


def line(x):return ' '.join(map(str,x))


def prepare():
    a,_,_=inputs()
    groups=profiles(a)
    X=set().union(*groups)
    data=''.join(line(z)+'\n'for z in sorted(X))
    primary=run('row_pairs',data=data).splitlines()
    secondary=run('check_rows',data=data).splitlines()
    assert len(primary)==len(set(primary))==8088
    assert sorted(primary)==sorted(secondary)
    retained=set()
    for t in primary:
        v=tuple(map(int,t.split()))
        x,y=v[:9],v[9:]
        assert x in X and len(y)==9 and all(r%2 for r in y)
        assert project(x,3)==(-5,-5,11) and project(y,3)==(-13,5,9)
        assert all(corr(x,k)+corr(y,k)==668*(k==0)-74 for k in range(9))
        retained.add(x)
    expected=[sum(g[x] for x in retained)//3 for g in groups]
    assert expected==[6572601792,4130082432,25032996864]
    assert len(retained)==907
    assert len({tuple(corr(x,k)for k in range(5))for x in X})==5051
    print('Row sums',len(X),'compatible pairs',len(primary),'first profiles',
          len(retained),'words by case',expected,flush=True)
    return trig()+encode(a)+'\n'+'\n'.join(sorted(map(line,retained)))+'\n'


def ranges():
    yield 0,243
    for i in range(243,19683,972):yield i,i+972


def verify(data,j):
    lo,hi=list(ranges())[j]
    outcomes=[]
    for name in ('permutations','check_permutations'):
        *candidates,report=run(name,lo,hi,data=data).splitlines()
        if candidates:raise RuntimeError('Inspect retained words',j,name,candidates)
        label,*numbers=report.split()
        assert label=='range'
        i,k,*stats=map(int,numbers)
        assert (i,k)==(lo,hi)and len(stats)==6
        assert stats[1::2]==[0,0,0]
        outcomes.append(stats[::2])
    assert outcomes[0]==outcomes[1]
    return outcomes[0]


def main():
    p=ArgumentParser(description=__doc__)
    t=p.add_mutually_exclusive_group()
    t.add_argument('--part',type=int,nargs='+')
    t.add_argument('--full',action='store_true')
    t.add_argument('--rows',action='store_true',help='Generate row profiles only')
    p.add_argument('--workers',type=int,default=1)
    args=p.parse_args()
    data=prepare()
    if args.rows:return
    counts=json.loads(Path(__file__).with_name('ranges.json').read_bytes())
    jobs=list(ranges())
    assert len(counts)==len(jobs)==21
    assert [sum(v)for v in zip(*counts)]==[6572601792,4130082432,25032996864]
    ids=range(len(jobs))if args.full else args.part or [0]
    assert len(set(ids))==len(ids) and all(0<=j<len(jobs)for j in ids)
    with ThreadPoolExecutor(max_workers=args.workers)as pool:
        for j,st in zip(ids,pool.map(lambda j:verify(data,j),ids)):
            assert counts[j]==st
            print('Checked',j,jobs[j],*st,flush=True)


if __name__=='__main__':main()
