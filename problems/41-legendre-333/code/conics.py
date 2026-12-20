"""Character values of conics on the 333-element subgroup.

The default check verifies the population, projections, per-frequency
rejection counts and digests. With --conics, recompute all the rows.
"""
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
from circle import points,plus,minus,mul,times,pow0,scale
from symmetric_check import brackets

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='d60ecb3ecd20687885ea0d18cd8dd5f5fb3d0d0d0082b853a93237ce1427b917'
P=1331
TAGS=('circle_conics','check_conics')


def digest(data):return sha256(data).hexdigest()


def read():
    data=(E/'conics.json').read_bytes()
    assert digest(data)==BOOK
    return json.loads(data)


def jobs():
    return [(a,i,min(P,i+50))for a in (0,1,2)for i in range(0,P,50)]


def validate(j,slices,record):
    target,failures,raw=record
    a,lo,hi=slices
    assert a==j//27 and len(target)==11 and len(failures)==166
    assert all(isinstance(x,int) and x>=0 for x in target+failures)
    assert target[0]<=6*target[1] and target[1]<=(hi-lo)*P
    assert sum(target[2:7])==target[1]*P
    assert sum(k*x for k,x in enumerate(target[2:7]))==333*target[1]
    assert target[7]>=target[8]>=target[9]==sum(failures) and target[10]==0
    head=' '.join(map(str,[a,lo,hi,*target]))+'\n'
    A=('tested '+head+' '.join(map(str,failures))+'\n').encode()
    B=('checked '+head).encode()
    assert raw==[digest(A),digest(B)]
    return A,B


def identities():
    pts=points()
    assert times(pts[1],pts[-1])==(1,0)
    assert gcd(P-1,333)==1 and (P**2-1)//((P-1)*333)==4
    i=(0,1);h=(1,1)
    assert times(i,i)==(10,0) and times(h,h)==(0,2)
    assert pow0(h,11)==(1,10) and pow0(i,11)==(0,10)
    assert pow0(pts[1],333)==(1,0)
    # Compare the five basis functions at every point with their
    # quartic numerators after multiplication by the square denominator.
    for u,v in pts:
        assert u!=10
        s=mul(v,pow0((plus(1,u),0),P-2)[0])
        s2=mul(s,s);s3=mul(s2,s);s4=mul(s2,s2)
        d=mul(plus(1,s2),plus(1,s2))
        x,y=times((u,v),(u,v))
        assert d and mul(u,d)==minus(1,s4)
        assert mul(v,d)==scale(plus(s,s3),2)
        assert mul(x,d)==plus(plus(1,scale(s2,5)),s4)
        assert mul(y,d)==scale(minus(s,s3),4)
    # Independent count of the admissible length-three profiles.
    table={}
    for u,v in product(range(-21,22,2),repeat=2):
        w=1-u-v
        if u<=v<=w<=21:table[u,v,w]=u*u+v*v+w*w
    admissible={v for v,t in table.items()if 446-t in table.values()}
    from lag_reflections import totals
    assert admissible==set(totals)
    _,cos=brackets(E/'cosines.txt')
    assert len(cos)==333
    assert (12924000-332)**2>167*10**12
    assert (25847000-471)**2>668*10**12 and 471**2>2*333**2


def controls(cache):
    # One actual positive input from the earlier character calculation.
    row=json.loads((E/'circle.json').read_bytes())['cases'][0]['row']
    assert len(row)==333 and row.count('-')==166 and set(row)==set('+-')
    src=cache.folder/'conic-control.in'
    src.write_bytes((E/'cosines.txt').read_bytes().rstrip()+b'\n'+row.encode()+b'\n')
    t=sum((row[j]=='-')<<j for j in range(4))
    for program,want in zip(TAGS,(f'sign 0 0 0 0 {t} 1 '+row,row)):
        cache.job(program+'-control',[cache.compile(program),'control'],stdin=src,
                  out=(want+'\n').encode())


def verify(cache=None,subset=None):
    identities()
    data=read()
    if cache is not None:controls(cache)
    assert len(data)==81
    totals=[]
    for j,(run,record)in enumerate(zip(jobs(),data,strict=True)):
        expected=validate(j,run,record)
        if cache is not None and (subset is None or j in subset):
            for prog,text in zip(TAGS,expected):
                cache.job(prog+'-'+str(j),[cache.compile(prog),*run],stdin=E/'cosines.txt',out=text,err=None)
    for a in range(3):
        t=list(map(sum,zip(*(x[0] for x in data[a*27:(a+1)*27]))))
        step=1+(a==2)
        burnside=sum(11**gcd(i*step,6)for i in range(6//step))//(6//step)
        assert t[:2]==[P**2,burnside]
        totals.append(t)
    print('Conic orbits and screens',totals)
    print('Total',list(map(sum,zip(*totals))))


if __name__=='__main__':verify()
