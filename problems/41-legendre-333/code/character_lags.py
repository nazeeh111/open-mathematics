"""Recompute all 332 lags at each terminal by exact integer multiplication."""
from collections import Counter
from hashlib import sha256
from struct import pack,unpack
from lift_check import Block
import check_pair

if not __debug__:
    raise SystemExit('Enable assertions.')

R=1<<16
N=R**333-1
Z=(1<<333)-1
TO_BITS=bytes.maketrans(b'01',b'\0\1')


def signs(mask):
    assert 0<=mask<=Z and mask.bit_count()==166
    return [1-2*((mask>>i)&1)for i in range(333)]


def correlation(p,q):
    # Use positives. Each coefficient is at most 334, below the radix.
    def product(mask):
        assert 0<=mask<=Z and mask.bit_count()==166
        digits=f'{Z^mask:0333b}'.encode('ascii').translate(TO_BITS)
        a=bytearray(666)
        a[::2]=digits
        b=bytearray(666)
        b[::2]=digits[::-1]
        return int.from_bytes(a,'little')*int.from_bytes(b,'little')*R
    w=(product(p)+product(q))%N
    t=unpack('<333H',w.to_bytes(666,'little'))
    assert t[0]==334 and sum(t)==2*167**2 and t[1:]==t[:0:-1]
    return [4*h-670 for h in t]


def graph_words(g,template,code):
    # Place each minority and transport the three signs by the generator.
    data=0
    s=10+111*g
    assert g in (1,2) and s**3%333==1
    for i in range(0,333,37):
        if i==0 or (i%111 and template[i%111]<0):data|=1<<i
    for t in (2,1,0):
        for k in range(11,-1,-1):
            j=pow(2,k,37)
            col=next(n for n in (j,j+37,j+74)if n%3==t)
            v=template[col]
            phase=-1
            if abs(v)==1:code,phase=divmod(code,3)
            else:assert abs(v)==3
            for i in (col,col+111,col+222):
                if (v<0)^((i%9)//3==phase):
                    data|=(1<<i)|(1<<(s*i%333))|(1<<(s*s*i%333))
    assert code==0 and data.bit_count()==166
    return data


def graph_pairs(job,plans,hits):
    g,j,*_=job
    templates,lists=plans
    i,x,ys,_=lists[j]
    *_,a,b=templates[i]
    for u,v,lag,value in hits:
        yield graph_words(g,a,u),graph_words(g,b,v),lag,value


def ten_pairs(j,plans,lines):
    templates,lists=plans
    i,x,ys,_=lists[j]
    *_,a,b=templates[i]
    blocks=[Block(x,a,t)for t in range(3)]
    for line in lines:
        row=line.split()
        if row[0]!='hit':continue
        p=sum(k.negative(int(i))for k,i in zip(blocks,row[3:6]))
        assert len(row[6])==333 and set(row[6])=={'+','-'}
        q=sum(1<<k for k,v in enumerate(row[6])if v=='-')
        yield p,q,int(row[7]),int(row[8])
    for k in blocks:k.ways.cache_clear()


def audit(pairs,control=False):
    # Test every lag, even at the records with failed margins.
    summary=Counter()
    best=[None,None]
    h=sha256()
    for i,(p,q,d,y)in enumerate(pairs):
        c=correlation(p,q)
        if control and i==0:assert c==check_pair.all_lags(signs(p),signs(q))
        assert all((z+2)%12==0 for z in c[1:])
        failures=[s for s in range(1,333)if c[s]!=-2]
        if not failures:
            pair=[signs(p),signs(q)]
            assert check_pair.check(pair)['accepted']
            raise RuntimeError('Legendre pair',pair)
        if d>0:
            assert d==failures[0] and y==c[d]
            count=len(failures)
            weight=sum(((x+2)//12)**2 for x in c[1:])
            summary[d]+=1
            for k,r in enumerate(([count,weight,i],[weight,count,i])):
                if best[k]is None or r<best[k]:best[k]=r
        else:assert d in (-1,0)and y==0
        summary[0]+=1
        h.update(pack('<333h',*c))
    return [sorted([d,n]for d,n in summary.items()),best,h.hexdigest()]


def selftest():
    from pathlib import Path
    import json
    root=Path(__file__).resolve().parents[1]
    cnt=0
    for f in sorted((root/'evidence'/'witnesses').glob('*.json')):
        pair=json.loads(f.read_bytes())
        a,b=pair
        p,q=[sum(1<<i for i,v in enumerate(x)if v==-1)for x in pair]
        assert signs(p)==a and signs(q)==b
        assert correlation(p,q)==check_pair.all_lags(a,b)
        cnt+=1
    assert cnt==8
    print('Direct integer products agree at all 333 lags of eight sign pairs.')


if __name__=='__main__':selftest()
