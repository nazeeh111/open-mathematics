"""Compare rational slopes with direct equal-distance labeling."""
if not __debug__:
    raise RuntimeError("verification requires assertions enabled")

from math import gcd


def direct(m):
    for s in range(1,1<<m,2):
        w=[s>>i&1 for i in range(m)]
        w+= [1-y for y in reversed(w)]
        sites=[]
        label=[]
        for i,v in enumerate(w):
            if v:
                sites.append(i)
                label.append(0 if not i else label[-1]+1-w[i-1])
        if not 0<label[-1]<m-1:
            continue
        a={}
        if all(a.setdefault(t-u,label[j]-label[i])==label[j]-label[i]
               for j,t in enumerate(sites) for i,u in enumerate(sites[:j])):
            yield s


def slope(m,d,l,choice):
    left=0
    for j in range(m):
        row,rem=divmod((2*j+1)*l,d)
        if not rem and not (choice>>(j//d))&1:
            row-=1
        left=(left<<1)|(row&1)
    if not left&1:
        left^=(1<<m)-1
    return left


def multiplicity(m,d):
    return (2*m-1+d)//(2*d)


def rounded(m):
    for d in range(3,2*m,2):
        for l in range(1,(d+1)//2):
            if gcd(l,d)!=1 or (d,l)==(2*m-1,m-1):
                continue
            for choice in range(1,1<<multiplicity(m,d)):
                yield slope(m,d,l,choice)


def count(m,omit=()):
    assert m>=2
    return sum(sum(gcd(i,d)==1 for i in range(1,(d+1)//2))
               *((1<<multiplicity(m,d))-1) for d in range(3,2*m,2)
               if d not in omit)-(2*m-1 not in omit)


if __name__=='__main__':
    for m in range(2,18):
        words=sorted(rounded(m))
        assert words==list(direct(m))
        assert len(words)==count(m)
        print(m,len(words))
