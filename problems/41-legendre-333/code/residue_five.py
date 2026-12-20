"""Five nonzero residues modulo three in the two length-37 projections.

Default: check reductions, interval sizes, sample masks, and join ledgers.
Full replay: also generate each list twice, compare every sorted mask, and
run both necessary-condition joins. A hash collision would require inspection.
"""
from itertools import combinations
from hashlib import sha256
from math import comb,isqrt
from pathlib import Path
import json
import cosines

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='1d74badcb47cc6858cd88d31a60c121de905c19651c76bbb3564d90f24961feb'
GENERATORS=('residue_five','check_residue_five')
MATCH=('five_match','check_five_match')
PRESET=((-1,0,-1),(5,0,-1),(1,1,-1),(-5,1,-1),(1,-5,-1),(1,1,5))
ORDER=((0,3,4,5),(1,2))
MASK=2**64-1


def line(xs):return (' '.join(map(str,xs))+'\n').encode()


def sha(x):return sha256(x).hexdigest()


def shape():
    # Put the first two residues at 0 and 1 and the second word's
    # negative residue at 0. The distances are counted without signs.
    d=lambda j:min(j%37,-j%37)
    solutions=[]
    for b,c in combinations(range(1,37),2):
        f=[1,d(c-b)]
        if all((f.count(i)-[d(b),d(c)].count(i))%3==0 for i in range(1,19)):
            solutions.append((b,c))
    assert solutions==[(1,19),(18,36)]
    # In either case the positive term at distance 18 can be placed at 1,
    # with the other positive at 0 and the negative at 2.
    for b,c in solutions:
        u,v=sorted((b,c),key=d)
        assert d(u)==1 and d(v)==18
        s=(-2*u)%37
        assert (s*v+2)%37==1 and d(s)==2
    found=set()
    for i,t in enumerate(((-1,0,-1),(1,1,-1))):
        found.add(t)
        for j,c in enumerate(t):
            if c:
                z=list(t)
                z[j]=-5*c
                if i==0 and j==2:z.reverse()
                found.add(tuple(z))
    assert set(PRESET)==found and len(found)==6
    for h in range(6):
        f,k=weight(h)
        assert k==(18,17,17,18,18,16)[h]
        for q in (ORDER[h][1:] if h<2 else ()):
            assert sum(9*weight(r)[0]+sum(v*v for v in PRESET[r])for r in (h,q))==650
    assert len(set(min(pow(2,j,37),-pow(2,j,37)%37) for j in range(18)))==18


def weight(h):
    n=34+PRESET[h].count(0)
    k,t=divmod(3*n+1-sum(PRESET[h]),6)
    assert not t
    return n,k


def signed(h,m):
    free=iter(3 if m>>i&1 else -3 for i in range(weight(h)[0]))
    return tuple(x or next(free) for x in PRESET[h]+(0,)*34)


def sample(h,m,c):
    z=signed(h,m)
    assert sum(z)==1 and sum(map(abs,z))<=111
    u=tuple((t+3)//2 for t in z)
    lag=lambda x,d:sum(x[j]*x[j-d] for j in range(37))
    for d in range(1,19):
        assert lag(z,d)==4*lag(u,d)-339
        a,b=[sum(t*c[(9*d*i+r)%333] for i,t in enumerate(z))for r in (0,111)]
        assert (a-b)**2+3*(a+b)**2<=3*25846200**2


def table():
    c=cosines.table()
    assert line([isqrt(668*10**12)+333])+line(c)==(E/'cosines.txt').read_bytes()
    assert (25846200-222)**2>668*10**12
    return c


def interval(h,i,row,c,state=None):
    n,k=weight(h)
    step=1<<(n-15)
    lo,hi=i*step,(i+1)*step
    v,count,total,squares,first,mid,last,d1,d2=row
    bits=i^(i//2)
    assert v==comb(n-5,k-bits.bit_count()) and v>=count>2
    assert 0<=squares<=MASK and 0<total<count*(1<<n)
    assert first<mid<last and count*first<total<count*last
    for m in (first,mid,last):
        assert m>>(n-5)==bits and m.bit_count()==k
        sample(h,m,c)
    paths=[]
    for prog,d in zip(GENERATORS,(d1,d2)):
        assert len(d)==64 and bytes.fromhex(d).hex()==d
        if state is None:continue
        x=state.job(f'{prog}-{h}-{i}',[state.compile(prog),h,lo,hi],
                    stdin=E/'cosines.txt',err=line([h,lo,hi,v,count,total]))
        assert sha(x.read_bytes())==d
        paths.append(x.resolve())
    if state is not None:
        state.job(f'five_equal-{h}-{i}',[state.compile('five_equal'),h,i,*paths],
                  sources=paths,out=line([h,i,*row[1:7]]))
    return paths


def match(n,r,info,kept,paths=None,state=None):
    length,checks=info
    assert 0<length<=kept[n] and len(checks)==len(ORDER[n])
    output=b''
    for h,v in zip(ORDER[n],checks):
        assert 0<=v<=MASK
        output+=line(['scan',h,kept[h],v])
        if h==n:output+=line(['keys',length])
    output+=b'matches 0\n'
    if state is not None:
        prog=MATCH[r]
        files=[paths[h,i][r]for h in ORDER[n]for i in range(32)]
        f=state.folder/f'{prog}-{n}.in'
        assert all('\n'not in str(p) for p in files)
        f.write_text(''.join(str(p)+'\n'for p in files))
        state.job(f'{prog}-{n}',[state.compile(prog),n],stdin=f,sources=files,out=output)
    return output


def read():
    data=(E/'residue-five.json').read_bytes()
    assert sha(data)==BOOK
    return json.loads(data)


def validate(record,state=None,subset=None):
    shape()
    c=table()
    lists,joins=record
    assert len(lists)==6 and len(joins)==2
    kept=[];visits=[];paths={}
    for h,block in enumerate(lists):
        assert len(block)==32
        for i,row in enumerate(block):
            use=(subset is None or (h,i)in subset)
            paths[h,i]=interval(h,i,row,c,state if use else None)
        visits.append(sum(z[0]for z in block))
        kept.append(sum(z[1]for z in block))
        assert visits[-1]==comb(*weight(h))
    assert sum(visits)==18020625810
    for n,a in enumerate(joins):
        assert len(a)==2
        assert a[0][0]==a[1][0]
        for r,info in enumerate(a):
            match(n,r,info,kept,paths,state if subset is None else None)
    return visits,kept


def verify(state=None,subset=None):
    print('Five residues',validate(read(),state,subset))


if __name__=='__main__':verify()
