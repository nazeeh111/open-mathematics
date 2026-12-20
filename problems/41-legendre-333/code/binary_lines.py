"""Full length-333 sign test for one line over the field of size 2^36."""
from hashlib import sha256
from math import gcd
from pathlib import Path
from itertools import product

if not __debug__:raise SystemExit("Use Python with assertions enabled.")
E=Path(__file__).resolve().parents[1]/'evidence'
L=2**36-1
BOOK='c8f1f8edcfceaeb7c26fa134d72167d79944cd1442f922e9e04a017d7164796d'
ROWS={9:[5733274,50046210,33087562,33088412],3:[17199757,18908923,16847654,16847654]}


def read():
    b=(E/'binary-lines.txt').read_bytes()
    assert sha256(b).hexdigest()==BOOK
    return b.splitlines(keepends=True)


def field():
    # Ordinary polynomial reduction. Bit i denotes the coefficient of Y^i.
    assert len({pow(2,i,37)for i in range(36)})==36
    def mul(u,v):
        s=0
        for i in range(36):
            if (u>>i)&1:s^=v<<i
        for i in range(s.bit_length()-1,35,-1):
            if (s>>i)&1:s^=(2**37-1)<<(i-36)
        return s
    def power(c,n):
        y=1
        for b in bin(n)[2:]:
            y=mul(y,y)
            if b=='1':y=mul(y,c)
        return y
    assert power(77,L)==1
    v=L
    for p in (3,5,7,13,19,37,73,109):
        assert v%p==0 and power(77,L//p)!=1
        while v%p==0:v//=p
    assert v==1
    for h in (3,9):
        z=power(77,L//h)
        assert power(z,h)==1 and power(z,h//3)!=1
        for i in range(36):
            a=1<<i
            v=a
            trace=0
            for _ in range(36):
                trace^=v
                v=mul(v,v)
            assert trace==(i!=0)
    # Two late failures. Recover all 333 signs, then apply each
    # character to their integer autocorrelation, allowing for 333
    # independent cosine errors. These labels came from a separate audit.
    scale=10**6
    _,*cos=map(int,(E/'cosines.txt').read_bytes().split())
    assert len(cos)==333
    for h,k,b,first in [(3,1921,95,(7,6)),(9,93,374,(8,0))]:
        masks=[]
        for r in range(9):
            y=power(77,k+r*(L//h))
            if y.bit_count()%2:y^=2**37-1
            masks.append(y)
        word=[1-2*(((masks[i%9]>>(i%37))^(b>>(i%9)))&1)for i in range(333)]
        assert sum(word)==1 and sum(sum(word[t::9])**2 for t in range(9))<=585
        lag=[sum(u*v for u,v in zip(word,word[j:]+word[:j]))for j in range(333)]
        err=sum(map(abs,lag))
        fail=[]
        for t in range(19):
            for f in range(9):
                if not (t or f):continue
                z=sum(a*cos[(37*f+9*t)*i%333]for i,a in enumerate(lag))
                if z-err>668*scale:fail.append((t,f))
                else:assert z+err<668*scale
        assert fail[0]==first
    values=range(-17,18,2)
    p={(3*(a*a+b*b+c*c)-1)//2 for a,b,c in product(values,repeat=3)if a+b+c==1}
    assert sorted(a for a in p if a<334 and 668-a in p)==[16,64,76,112,172,256,268,304]
    assert 16*(38*38+148)>38*668


def verify():
    field()
    taken=read()
    sums={}
    for label in ('done','audit'):
        for h in (9,3):
            m=L//(37*h)
            n=0
            records=[]
            while n<m:
                tag,u,a,b,*rest=taken.pop(0).split()
                assert (tag.decode(),int(u),int(a))==(label,h,n)
                assert n<int(b)<=m
                n=int(b)
                t=list(map(int,rest))
                if label=='done':
                    total,weighted,cases,filters,words,nine,first,six,final,y,z=t
                    assert weighted==total*h*37 and nine>=first>=six>=final==y==z==0
                else:
                    total,cases,filters,words,nine,final=t
                assert 0<=filters<=cases<=total<=36*cases
                assert 0==final<=nine<=words<=512*filters
                records.append(t)
            values=list(map(sum,zip(*records,strict=True)))
            assert values[0]==m
            count=sum(gcd(m,2**i-1)for i in range(36))
            assert count==36*values[2 if label=='done'else 1]
            sums[label,h]=values
    assert not taken
    for h in (9,3):
        x,y=sums['done',h],sums['audit',h]
        assert (x[0],x[2],x[4])==(y[0],y[1],y[3])
        assert [x[2],x[4],x[5],y[4]]==ROWS[h]
        print('Binary sign lines',h,ROWS[h],flush=True)


def replay(state):
    verify()
    for line in read():
        tag,h,a,b,*_=line.decode().split()
        prog='binary_lines' if tag=='done' else 'check_binary_lines'
        name=f'{prog}-{h}-{a}'
        p=state.folder/(name+'.in')
        p.write_bytes((E/'cosines.txt').read_bytes()+b'\n'+f'{h} {a} {b}\n'.encode())
        state.job(name,[state.compile(prog)],stdin=p,out=line,err=None)


if __name__=='__main__':verify()
