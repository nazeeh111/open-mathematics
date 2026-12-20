"""Exhaustive check of the lattice test at length 13, prime 7.

The two outputs are sets of sign pairs modulo the two translations.
The direct enumeration and the root calculation use different variables.
"""
from collections import defaultdict,Counter
from itertools import combinations

if not __debug__:raise SystemExit("Use assertions.")

n=13
p=7
I=range(n)
zero=(0,)*n
unit=(2,)+(1,)*(n-1)
q=p**6
order=q+1
R=order//n

def reverse(x):return tuple(x[-i]for i in I)
def dot(a,b):return sum(i*j for i,j in zip(a,b,strict=True))
def sub(a,b):return tuple(i-j for i,j in zip(a,b,strict=True))
def neg(a):return tuple(-v for v in a)
def shift(x):return x[-1:]+x[:-1]
def canonical(x):return min(x[j:]+x[:j]for j in I)
def moment(x):return sum(i*v for i,v in enumerate(x))%n

def multiply(x,y):
    return tuple(sum(x[j]*y[i-j]for j in I)%p for i in I)

def power(x,a):
    t=unit
    while a:
        if a&1:t=multiply(t,x)
        x=multiply(x,x)
        a//=2
    return t


def lines():
    assert len({pow(p,i,n)for i in range(12)})==12
    assert pow(p,6,n)==n-1
    a=(5,1,1)+(0,)*10
    f=power(a,(q-1)//2)
    step=multiply(f,f)
    assert order==2*5**2*13*181
    assert power(step,order)==unit
    assert all(power(step,order//l)!=unit for l in [2,5,13,181])
    assert power(step,R)==unit[-7:]+unit[:-7]
    for j in range(R):
        assert not sum(f)%p
        assert tuple((a+b)%p for a,b in zip(multiply(f,reverse(f)),unit))==zero
        yield j,f
        f=multiply(f,step)


def short():
    # The shorter component of an integer vector of norm squared 14
    # has even norm at most 6. Up to position, these are the possibilities.
    for k in range(1,4):
        for i in combinations(I,k):
            for j in combinations(set(I)-set(i),k):
                yield tuple(int(t in i)-int(t in j)for t in I)
    for i in I:
        for j,k in combinations(set(I)-{i},2):
            z=tuple(2*(t==i)-(t==j)-(t==k)for t in I)
            yield z
            yield neg(z)


def integrate(x):
    assert not sum(x) and moment(x)==p
    u=[0]
    for i in range(1,n):u.append(u[-1]-x[i])
    s,r=divmod(p-sum(u),n)
    assert not r
    u=tuple(t+s for t in u)
    assert sub(shift(u),u)==x and sum(u)==p
    assert all(t in (0,1)for t in u)
    return u


def audit(x,y):
    assert dot(x,x)+dot(y,y)==2*p
    a,b=x,y
    for k in range(1,n):
        a,b=shift(a),shift(b)
        assert dot(a,x)+dot(b,y)==(-p if k in (1,n-1)else 0)
    u=integrate(x)
    v=integrate(y)
    for k in range(1,n):
        assert sum(u[i]*u[i-k]+v[i]*v[i-k]for i in I)==p
    return canonical(u),canonical(v)


def roots():
    partial=[]
    for x in short():
        if moment(x)!=p or canonical(x)!=x:continue
        partial.append((x,tuple((i,x[i])for i in I if x[i]),dot(x,x)))
    assert len(partial)==len({x for x,b,c in partial})
    types=Counter()
    for x,b,c in partial:types[c]+=1
    print('Short inputs',dict(types))
    out={}
    for j,f in lines():
        # Each residue of y mod seven has a unique centered lift in [-3,3].
        # Norm at most 12 implies that all coordinates lie in this interval.
        slots={a:tuple((a*f[t])%p for t in I)for a in (-2,-1,1,2)}
        found=False
        for x,b,ex in partial:
            ys=[0]*n
            for i,v in b:
                w=slots[v]
                for t in I:ys[t]+=w[t-i]
            ey=2*p-ex
            s=0
            for t in I:
                u=(ys[t]+3)%7-3
                s+=u*u;ys[t]=u
                if s>ey:break
            if s!=ey or sum(ys):continue
            m=moment(ys)
            if m not in (p,n-p):continue
            y=tuple(ys)
            if not dot(x,shift(x))+dot(y,shift(y)):continue
            assert not found
            if m==p:z=audit(x,y)
            else:z=audit(reverse(y),neg(reverse(x)))
            assert z not in out
            out[z]=j
            found=True
    print('Lines',R,'after the relative shifts. Pairs',len(out))
    return set(out)


def direct():
    groups=defaultdict(list)
    for s in combinations(I,p):
        a=tuple(1 if i in s else -1 for i in I)
        key=tuple(sum(a[i]*a[i-j]for i in I)for j in range(1,n))
        groups[key].append(a)
    out=set();count=0
    for k,v in groups.items():
        other=tuple(-2-t for t in k)
        for x in v:
            a=canonical(tuple(int(t==1)for t in x))
            for y in groups.get(other,()):
                b=canonical(tuple(int(t==1)for t in y))
                out.add((a,b));count+=1
    assert count==len(out)*n*n
    print('Direct signed pairs',count,'before the two translations,',len(out),'after them')
    return out

if __name__=='__main__':
    a=direct()
    b=roots()
    assert a==b and len(a)==42
    print('Compared both complete lists')
