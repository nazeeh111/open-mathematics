"""An independent verification by packed integer products, direct moments
of all three cyclic rotations, and ternary elimination in another basis."""
from array import array
from itertools import product
from pathlib import Path
from math import gcd
import json
from span_check import index
from residuals import determinant

if not __debug__:
    raise SystemExit('Enable assertions.')
ROOT=Path(__file__).resolve().parents[1]
M=(1<<(16*333))-1
SLOTS={(j%9,j%37):j for j in range(333)}
ORD=[SLOTS[t,pow(2,d,37)]for t in (1,4,7)for d in range(12)]
AXIS=[j for j in range(1,333)if j%3==0 or j%37==0]
UNITS=[i for i in range(1,333)if gcd(i,333)==1]


def counts(w):
    # Ordinary integer multiplication gives cyclic convolution in base 2^16.
    # There are no carries since each coefficient is at most 4*333.
    x=sum((1+j)<<(16*i)for i,j in enumerate(w))
    y=sum((1+w[-i])<<(16*i)for i in range(333))
    a=array('H')
    a.frombytes(((x*y)%M).to_bytes(2*333,'little'))
    import sys
    if sys.byteorder=='big':a.byteswap()
    assert a[0]==668
    return [k-335 for k in a]


def marg(w,n):
    q=[0]*n
    for i,x in enumerate(w):q[i%n]+=x
    return tuple(q)


def allowed(w,h):
    c=sum(i*x for i,x in enumerate(w))%333
    return [u for u in UNITS if all(w[(u*j+c)%333]==w[(j+c)%333] for j in range(333))]==sorted([1,h,h*h%333])


def shifts(code,h,sh,lo):
    assert len(code)==333 and set(code)=={'+','-'}
    w=[1 if x=='+'else -1 for x in code]
    assert sum(w)==1 and allowed(w,h)
    assert all(w[h*i%333]==w[i]for i in range(333))
    a=[]
    for j,k in product(range(3),repeat=2):
        v=[w[SLOTS[(i+3*(0,j,k)[i%3])%9,i%37]]for i in range(333)]
        assert marg(v,9)==sh and marg(v,111)==lo
        a.append(counts(v))
    for i in AXIS:assert all(row[i]==a[0][i]for row in a)
    return a


def physical(p,h,sh,lo):
    a,b=(shifts(c,h,sh[i],lo[i])for i,c in enumerate(p))
    assert all(a[0][i]+b[0][i]==-2 for i in AXIS)
    for n in (9,111):
        assert marg([x+y for x,y in zip(a[0],b[0])],n)==(668-666//n,)+(-666//n,)*(n-1)
    for v,w in product(a,b):
        e=tuple((v[i]+w[i]+2)//4 for i in ORD)
        assert any(e)and all(x+y+z==0 for x,y,z in zip(e,e[12:],e[24:]))
        yield e


def basis(e):
    u=e[:24]
    # Use plain squares and put the constant last. Two is invertible.
    return [x*u[j] for i,x in enumerate(u) for j in range(i,24)]+list(u)+[1]


def independent(vectors):
    # A coordinate in F_3 is stored as one of the three bits 1,2,4.
    mask=((1<<(3*325))-1)//7
    piv={}
    for v in vectors:
        data=sum(1<<(3*i+x%3)for i,x in enumerate(v))
        while data!=mask:
            m=(data^mask).bit_length()-1
            j=m//3
            if j not in piv:
                a,b,c=(data>>k&mask for k in range(3))
                piv[j]=(m%3,a,b,c)
                break
            lead,a,b,c=piv[j]
            if lead==m%3:b,c=c,b
            data=((data&(a*7))|
                  ((data&b*3)<<1)|((data&b*4)>>2)|
                  ((data&c*6)>>1)|((data&c)<<2))
        else:return False
    return len(piv)==325


def verify_moments(record):
    h=record['action'];pairs=record['inputs']
    sh,lo=[tuple(marg([1 if c=='+'else -1 for c in w],n)for w in pairs[0])for n in (9,111)]
    pts=[e for p in pairs for e in physical(p,h,sh,lo)]
    selected=[pts[i*81]for i in record['linear']]
    rows=[(e[k:]+e[:k])[:24]+(1,)for e in selected for k in (0,12,24)]
    # An exact index computation without choosing 13 omissions.
    d=determinant(rows[:3]+[rows[3*i+j]for i in range(1,12)for j in (0,1)])
    assert d and index(rows,d)==1
    assert independent(basis(pts[i])for i in reversed(record['mod3']))
    g=0
    for ids,n,weights in record['relations']:
        g=gcd(g,n)
        assert sum(weights)==n
        triples=[pts[j]for j in ids]
        # Check the averaged constant, linear and ordinary quadratic coefficients.
        for i in range(24):
            for j in range(i,24):
                assert sum(t*sum(z[(k+i)%36]*z[(k+j)%36]for k in (0,12,24))
                           for z,t in zip(triples,weights))==0
    while g>1 and not g%3:g//=3
    assert g==1
    return sh,lo


def main():
    db=json.loads((ROOT/'evidence/profile-quadratics.json').read_bytes())
    assert len(db)==48
    keys=set()
    for i,rec in enumerate(db):
        sh,lo=verify_moments(rec)
        h=rec['action']
        assert (h,sh)not in keys
        keys.add((h,sh))
        print('verified',i,h,sh[0][:3],len(rec['relations']),flush=True)
    print('All 48 groups verified.')


if __name__=='__main__':main()
