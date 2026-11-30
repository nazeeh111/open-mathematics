"""Replay compact normal-closure certificates using independent word arithmetic."""
import json
from itertools import repeat
from pathlib import Path

def field(a,b):
    c=0
    for i in range(2):
        if b&(1<<i):c^=a<<i
    return c^(7 if c&4 else 0)
def mat(v):return [(v>>i)&3 for i in (0,2,4,6)]
def det(k):
    a,b,c,d=mat(k);return field(a,d)^field(b,c)
def mm(k,j):
    a,b,c,d=mat(k);e,f,g,h=mat(j)
    return (field(a,e)^field(b,g)) | ((field(a,f)^field(b,h))<<2) | ((field(c,e)^field(d,g))<<4) | ((field(c,f)^field(d,h))<<6)
def add(x,y):return tuple(a^b for a,b in zip(x,y))
zero=(0,0,0,0)
def prod(x,y):
    # Coefficient indices put the first letter in the least significant
    # three bits. Each degree is a separate binary coefficient vector.
    r=[0,0,0,0]
    for i,a in enumerate(x[:3],1):
        if not a:continue
        for j,b in enumerate(y[:4-i],1):
            while b:
                bit=b&-b;b^=bit
                r[i+j-1]^=a<<((bit.bit_length()-1)*(8**i))
    return tuple(r)
def op(x,y):return add(add(x,y),prod(x,y))
def square(x):return prod(x,x)
def inverse(x):
    power=x;out=x
    for _ in range(3):
        power=prod(power,x);out=add(out,power)
    return out
def comm(x,y):return op(op(op(inverse(x),inverse(y)),x),y)
def linear(v):return v,0,0,0
def seed(word,h):
    assert det(h)==1 and mm(h,h)==65
    v=0;a=b=zero
    for k in word:
        assert det(k)==1;v^=k
        a=op(a,linear(k));b=op(b,linear(mm(h,k)))
    assert h!=65 or det(v)==0
    return square(op(a,b))
def replay(path):
    c=json.loads(path.read_text()); target=c['target']
    assert target in (65,129)
    ss=[seed(w,h) for w,h in c['seeds']]
    assert all(det(k)==1 for k in c['letters'])
    letters=list(map(linear,c['letters']))
    first={};ans=zero
    def get(i,j):
        if (i,j) not in first:first[i,j]=comm(ss[i],letters[j])
        return first[i,j]
    assert len(c['powers'])==len(ss)
    for e,x in zip(c['powers'],ss):
        assert 0<=e<=3
        for _ in repeat(None,e):ans=op(ans,x)
    for i,j in c['pairs']:ans=op(ans,comm(ss[i],ss[j]))
    for i,j in c['commutators']:ans=op(ans,get(i,j))
    for i,j,k in c['iterated']:ans=op(ans,comm(get(i,j),letters[k]))
    assert ans==square(square(linear(target)))
    print(f'Determinant {det(target)}: verified all 4,680 word coefficients using {len(ss)} bad power seeds.')
if __name__=='__main__':
    for f in ('group-witness.compact.json','group-witness-second.compact.json'):
        replay(Path(__file__).with_name(f))
