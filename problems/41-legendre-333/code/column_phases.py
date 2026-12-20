"""Column rotations on square and fourth-power classes at length 111.

The programs test only the stated family of projected solutions.
A letter a or c specifies the orientation of a three-letter column
of weight one, b is constant and d has all magnitudes three.
"""
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='3eee258e26df24c42973e80b812dd8ae96615dc349ff2e47741b15643216330e'
TWO=('column_two','check_column_two')
FOUR=('column_four','check_column_four')

# labels 0,1,2,3 mean e=-1,0,+1, or h!=0


def val(z):return z-1 if z<3 else 0


def H(z):return int(z==3)


def cost(z):return (1,0,1,3)[z]


def rev(z):return 2-z if z<3 else 3


def orbit(x):
    for i,j in product(range(2),repeat=2):
        for k in range(0,4,2 if 3 in x else 1):
            def transform(r,h):
                return tuple((rev if h else int)(x[4*r+(l+k+2*h)%4]) for l in range(4))
            yield transform(0,i)+transform(1,j)


def labels():
    for X in product(range(4),repeat=8):
        if sum(map(cost,X))!=6:continue
        if X!=min(orbit(X)):continue
        yield X
ds=[b*pow(16,i,37)%37 for b in (1,2)for i in range(9)]
assert len(set(ds+[(37-d)for d in ds]))==36
T={pow(2,i,37):i%4 for i in range(36)}


def code(x):return ''.join('abcd'[i]for i in x)


def data(x):
    e=[];h=[]
    for r in (0,1):
        e.append([0]+[val(x[4*r+T[j]])for j in range(1,37)])
        h.append([0]+[(-1)**(1+r+T[j])*H(x[4*r+T[j]])for j in range(1,37)])
    return e,h


def reduce(x):
    if 3 not in x and all(x[t]==x[t+2]for t in (0,1,4,5)):return 'paired'
    if not sum(map(cost,x[:4]))or not sum(map(cost,x[4:])):return 'constant'
    e,h=data(x)
    a=[]
    for d in ds:
        g=[(2-r*3)*(e[r][d]-e[r][-d])for r in (0,1)]
        if sum(g)%3:return 'first'
        n=sum(abs(e[r][l])for l in (d,-d)for r in range(2))
        a.append(n)
        if not n:
            s=sum(sum(y[j]*y[j-d]for j in range(37))for y in e)
            if (s+sum((2-3*r)*(h[r][d]+h[r][-d])for r in (0,1)))%3:return 'second'
    return tuple(sorted([a[0],a[9]]))


def rotations(z):
    x,y=z
    return {(x,y),(-y,x-y),(y-x,-x)}


def column_shapes():
    for s in (1,-1):
        counts=Counter()
        for u,v,w in product((-3,-1,1,3),repeat=3):
            if u+v+w!=3*s:continue
            z=((u-w)//2,(v-w)//2)
            k=sum(abs(t)==3 for t in (u,v,w))
            possible=[(0,0,0),(1,1,2),(1,-1,-2),(3,-3*s,0)]
            tag,=[i for i,(m,x,y)in enumerate(possible)if k==m and z in rotations((x,y))]
            counts[tag]+=1
        assert counts=={0:1,1:3,2:3,3:3}
    assert len(ds)==len(set(ds))==18
    assert (16**9)%37==1 and (16**3)%37!=1


@cache
def families():
    column_shapes()
    c=Counter()
    keep={}
    single=[]
    for x in labels():
        label=code(x)
        reason=reduce(x)
        c[reason]+=1
        if reason==(0,0):
            assert label in ('bbbdbbbd','bbdbbbdb')
        elif reason=='paired':
            single.append(label)
        elif isinstance(reason,tuple):
            keep[label]=reason
    assert c==dict([('first',387),('constant',24),('second',23),('paired',4),
                    ((2,4),8),((3,3),6),((0,3),6),((0,0),2)])
    # Recover all four paired classes from the two possible centers
    # and the two relative signs after normalizing the square class.
    found=set()
    for m,s in product(range(2),(1,-1)):
        a=(2,1+s)*2
        b=(2,1)*2
        found.add(code(min(orbit(a+b if m else b+a))))
    assert found==set(single)
    return keep


def small_jobs():
    for m,s in product(range(2),(1,-1)):
        for lo in range(0,19683,1458):yield m,s,lo,min(19683,lo+1458)


def large_jobs():
    for name in families():
        if name in ('aaacbcba','abcbcaaa'):
            for j in range(0,6561,243):yield name,j,j+243
            yield name,6561,19683
        else:yield name,0,19683


def least(n):
    v=n
    for _ in range(8):
        v=v//3+v%3*6561
        if v<n:return False
    return True


@cache
def starts(a,b):
    return sum(least(n)for n in range(a,b))


def digest(x):return sha256(x).hexdigest()


def read():
    data=(E/'column-phases.json').read_bytes()
    assert digest(data)==BOOK
    return json.loads(data)


def make(text,x,numbers):
    return (' '.join(map(str,[text,*x,*numbers]))+'\n').encode()


def totals(rows):return list(map(sum,zip(*rows)))


def validate(lists,state=None,subset=None):
    part1,part2=lists
    old=defaultdict(list)
    grouped=defaultdict(list)
    assert starts(0,19683)==2195
    for j,(key,item)in enumerate(zip(small_jobs(),part1,strict=True)):
        m,s,lo,hi=key
        row,h=item
        assert len(row)==24 and sum(row[:5])==starts(lo,hi)
        assert row[5]==sum(3**(9+k)*v for k,v in enumerate(row[:5]))
        assert row[-1]==0 and all(a>=b for a,b in zip(row[5:],row[6:]))
        out=make('cases',key,row)
        assert digest(out)==h
        old[m,s].append(row)
        if state is not None and (subset is None or (0,j)in subset):
            for name in TWO:
                state.job(name+'-'+str(j),[state.compile(name),*key],out=out)
    for (m,s),lines in old.items():
        z=totals(lines)
        assert z[:5]==([1932,240,20,2,1]if s==1 else [0,0,2195,0,0])
        assert z[5]==(58399461 if s==1 else 388837665)
    for j,(key,item)in enumerate(zip(large_jobs(),part2,strict=True)):
        name,lo,hi=key
        case=families()[name]
        common,f,g,u,v=item
        n,k,*dims=common
        assert len(dims)==19 and sum(dims)==k<=n
        assert n==starts(lo,hi)*(19683 if case==(3,3)else 1)
        count=sum(a*3**i for i,a in enumerate(dims))
        if case!=(2,4):assert f==g
        for tag,row,h in zip(FOUR,(f,g),(u,v)):
            assert len(row)==19 and count==row[0] and row[-1]==0
            assert all(a>=b for a,b in zip(row,row[1:]))
            out=make('shard',key,common+row)
            assert digest(out)==h
            if state is not None and (subset is None or (1,j)in subset):
                state.job(tag+'-'+str(j),[state.compile(tag),*key],out=out)
        grouped[case].append((n,k,count))
    summary={k:totals(v)for k,v in grouped.items()}
    assert summary=={(2,4):[17560,14140,10142413704],(3,3):[259225110,117756990,241484166],
                     (0,3):[13170,13170,13170]}
    return 2*(58399461+388837665),summary


def verify(state=None,subset=None):
    print('Cyclic rotations of columns',validate(read(),state,subset))


if __name__=='__main__':verify()
