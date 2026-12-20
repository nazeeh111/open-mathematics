"""Weights of unitary words of length 37 over the field of three elements."""
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit('Use Python with assertions enabled.')

N=19684
J=(1<<37)-1
COUNTS=(37,0,0,0,59940,2188476,23998866,101323464,160217400,86552176,12759228,360084,185)
E=Path(__file__).resolve().parents[1]/'evidence'


def product(x,y):
    a=int.from_bytes(x,'little')*int.from_bytes(y,'little')
    # The ordinary coefficients are at most 37*4. There are no carries.
    z=a.to_bytes(74,'little')
    return bytes((z[j]+z[j+37])%3 for j in range(37))


def power(e,x,m):
    z=e
    while m:
        if m%2:z=product(z,x)
        x=product(x,x)
        m//=2
    return z


def masks(x):
    return (sum(1<<j for j,u in enumerate(x) if u==1),
            sum(1<<j for j,u in enumerate(x) if u==2))


def generator(r):
    square={i*i%37 for i in range(37)}
    e=bytes(0 if i in square else 2 for i in range(37))
    assert product(e,e)==e
    v=bytes(int(i in (0,1,r)) for i in range(37))
    w=power(e,v,N-2)
    assert product(e,w)==w and product(w,w[:1]+w[:0:-1])==e
    assert power(e,w,N)==e and all(power(e,w,N//p)!=e for p in (2,7,19,37))
    return e,w


def counts():
    e,g=generator(6)
    assert N==37*532 and 3**9%37==36
    # Powers of three act on the first exponent modulo 532.
    taken=set()
    pairs=[]
    for i in range(532):
        if i in taken:continue
        orbit={i*pow(3,k,532)%532 for k in range(18)}
        assert not taken&orbit
        taken.update(orbit)
        pairs.append((masks(power(e,g,i)),37*len(orbit)))
    assert len(taken)==532
    # At each position J+u+v is zero exactly when v equals 2-u.
    sums=Counter()
    step=bytes(g[19*j%37]for j in range(37))
    v=bytes(e[19*j%37]for j in range(37))
    for _ in range(N):
        a,b=masks(v)
        c=J^a^b
        for (h,k),mult in pairs:
            zeros=(c&k)|(a&h)|(b&(J^h^k))
            sums[37-zeros.bit_count()]+=mult
        v=product(v,step)
    assert sum(sums.values())==N*N and all(i%3==1 for i in sums)
    return tuple(sums[i] for i in range(1,38,3))


def verify(cache=None):
    e,g=generator(4)
    assert ''.join(map(str,g))=='1100002020021211202020221100011202200'
    assert ''.join(map(str,e))=='0020022020000222022220222000020220020'
    assert counts()==COUNTS
    data=(E/'unitary-counts.txt').read_bytes()
    assert data.decode().splitlines()[4:]==[
        f'{3*i+1} {n} {n//37}' for i,n in enumerate(COUNTS)]
    if cache is not None:
        cache.job('unitary_counts',[cache.compile('unitary_counts')],out=data)
    print('Unitary residue words at 37',sum(COUNTS),COUNTS)


if __name__=='__main__':verify()
