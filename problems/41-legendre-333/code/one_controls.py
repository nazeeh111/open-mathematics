"""Independent checks on published examples of the primitive ideal tests."""
from collections import Counter
from functools import cache
from math import isqrt,prod
import json
import one_places as t
import one_finish as end
import one_divisors as div
import one_screen as screen

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

E=t.E
CONTROL='b1736ea12bcba439b5dd1accd6616e52d51b924468b8692f429aaaf965ce4451'


def check_order(table):
    """Every prime above 10,000 has an element of order p-1."""
    known=set()
    def prime(p):
        assert type(p)is int and p>=2
        if p<=10000:assert all(p%i for i in range(2,isqrt(p)+1))
        else:assert p in known
    for p,b,fs in table:
        assert type(p)is int and p>10000 and p not in known
        assert type(b)is int and 1<b<p and pow(b,p-1,p)==1
        assert prod(q**e for q,e in fs)==p-1
        for q,e in fs:
            assert type(e)is int and e>0
            prime(q)
            assert pow(b,(p-1)//q,p)!=1
        known.add(p)
    return prime


def direct(word,code):
    """Form the three factors as actual cyclic words at length 333."""
    v=t.signs(word,code)
    u=[i for i in range(333)if v[i%37][i%9]<0]
    assert len(u)==166
    z=[0]*333
    z[0]=167
    for i in u:
        for j in u:z[i-j]-=1
    # Shift all coefficients by the same integer during multiplication.
    # Use a radix larger than every possible convolution coefficient.
    def mul(a,b):
        x,y=min(a),min(b)
        n=333*(max(a)-x)*(max(b)-y)
        step=(n.bit_length()+7)//8 or 1
        def pack(w,m):
            return int.from_bytes(b''.join((v-m).to_bytes(step,'little')for v in w),'little')
        data=(pack(a,x)*pack(b,y)).to_bytes(666*step,'little')
        off=y*sum(a)+x*sum(b)-333*x*y
        def get(i):
            return int.from_bytes(data[step*i:step*(i+1)],'little')
        return [get(j)+get(j+333)+off for j in range(333)]
    # 112 and 223 fix the 37-coordinate and cycle primitive ninth roots.
    w=mul(mul(z,[z[112*i%333]for i in range(333)]),[z[223*i%333]for i in range(333)])
    def at(i,j):return w[(37*i+297*j)%333]
    for j in range(37):
        for i in (1,2):assert at(i,j)==at(i+3,j)==at(i+6,j)
        assert at(3,j)==at(6,j)
    a=[at(0,j)-at(3,j)for j in range(37)]
    s=[a[j]for j in (0,1,2,4,8,16,32)]
    assert t.expand(s)==a
    return s


@cache
def data():
    b=(E/'one-controls.json').read_bytes()
    assert div.sha(b)==CONTROL
    return json.loads(b)


def verify(vectors=None):
    if vectors is None:
        raw=(E/'one-vectors-high.json').read_bytes()
        assert div.sha(raw)=='df80bc9edeb570cc4ebfd73c1d71c52fbfeb8bf5ec9fc577442dcd88d6846ad1'
        vectors=json.loads(raw)
    a=data()
    prime=check_order(a['primes'])
    e=t.cases.read()
    low=t.lower_table(e)
    assert len(low)==3668
    sets={n:(words,m,t.stage(n,e))for n,words,m in t.cases.cases(e)}
    log=end.lower.vector_table(list(screen.vectors())+list(vectors))
    t.sym.check_characters()
    end.aux.vectors()
    counter=Counter()
    seen=set()
    for name,row,ps,info,result in a['test']:
        k,c,g,*w=row
        words,choices,moving=sets[name]
        assert 0<=k<len(words) and (name,k,c)not in seen
        seen.add((name,k,c))
        word=words[k]
        assert word[2]==g and direct(word,c)==w
        n=t.factors.norm(w)
        assert n==prod(p**e for p,e in ps)
        for p,e in ps:
            prime(p)
            assert type(e)is int and e>=1
        assert [v[0]for v in ps]==sorted({p for p,e in ps})
        weak=[(p,e,j)for p,e in ps if (j:=t.factors.classify(g,p,e))]
        assert weak and all(j>0 for p,e,j in weak)
        selected=choices[word[:2]]
        active=word[:2]in moving
        value=t.initial(word,c,w,n,weak,selected,active,low)
        assert div.encoded(value)==div.encoded(info)
        assert result==end.finish(word,c,w,n,selected,active,low,value,log)
        counter[result]+=1
    assert len(seen)==89
    print('Direct 333-point products and primitive checks',len(seen),dict(counter),flush=True)


if __name__=='__main__':verify()
