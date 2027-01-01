"""Rational Bernstein certificate for the sharp fourth restriction test.
Coordinates are a,b,c in [0,1], ordered adjacent modulus ratios, and h.
All checks are exact. No numerical optimizer or symbolic dependency.
"""
import itertools,math,sys,json,functools
from collections import Counter
from fractions import Fraction as Q
from math import comb,lcm
axes=range(4)
unit=[tuple(int(i==j) for i in axes) for j in axes]
zero=(0,0,0,0)
adjacent='+-+-'
mirror='+--+'
patterns=('+++-','++-+','++--',adjacent,mirror)
def add(X,Y):
    s=Counter(X);s.update(Y)
    return {p:v for p,v in s.items() if v}
def mul(X,Y):
    z=Counter()
    for p,v in X.items():
        for q,w in Y.items():z[tuple(a+b for a,b in zip(p,q))]+=v*w
    return {p:v for p,v in z.items() if v}
def derivative(A,i):
    return {tuple(a-b for a,b in zip(p,unit[i])):p[i]*v for p,v in A.items() if p[i]}
def evaluate(A,w):
    return sum(v*math.prod(x**a for a,x in zip(p,w) if a) for p,v in A.items())
def polynomial(pattern):
    # P_4/h times product over i<j of (1-sign_i sign_j * s_i...s_{j-1})^2.
    # Enumerate orders, break into chains, keep only increasing chain minima.
    pairs=list(itertools.combinations(range(4),2))
    edge={(i,j):tuple(int(i<=l<j) for l in axes) for i,j in pairs}
    answer={}
    for p in itertools.permutations(range(4)):
        for bits in range(8):
            cuts=[0]+[j+1 for j in range(3) if bits>>j&1]+[4]
            blocks=[p[i:j] for i,j in zip(cuts,cuts[1:])]
            heads=list(map(min,blocks))
            if heads!=sorted(heads):continue
            used={};part={zero:1}
            for i in range(1,len(blocks)):part=mul(part,{unit[3]:1,zero:-i})
            for block in blocks:
                for i,j in zip(block,block[1:]):used[min(i,j),max(i,j)]=int(i>j)
            for i,j in pairs:
                q=edge[i,j];r=tuple(2*t for t in q)
                if (i,j) in used:
                    if used[i,j]:part=mul(part,{r:1})
                else:part=mul(part,{zero:1,q:(-2 if pattern[i]==pattern[j] else 2),r:1})
            answer=add(answer,part)
    return answer
def specialize(A,constant):
    s=Counter()
    for e,v in A.items():
        p=list(e)
        for i,t in constant.items():v*=t**p[i];p[i]=0
        s[tuple(p)]+=v
    return {p:v for p,v in s.items() if v}
def keybox(bounds):
    return tuple((Q(a),Q(b)) for a,b in bounds)
@functools.lru_cache(None)
def transform(n,a,b):
    # The i-th coefficient of x^p for x=a+(b-a)t in Bernstein degree n.
    # It is the expected product of p draws from n balls, i labelled b.
    v=lcm(a.denominator,b.denominator);x=int(a*v);y=int(b*v)
    M=lcm(*(comb(n,p) for p in range(n+1)))
    out=[]
    for p in range(n+1):
        z=[]
        for i in range(n+1):
            t=sum(comb(i,k)*comb(n-i,p-k)*y**k*x**(p-k) for k in range(p+1))
            if t:z.append((i,t*v**(n-p)*(M//comb(n,p))))
        out.append(z)
    return out
def bernstein(A,bounds,shape=None):
    shape=shape or tuple(max(p[i] for p in A) for i in axes)
    f=A
    for i in [3,1,2,0]:
        T=transform(shape[i],*bounds[i]);r=Counter()
        for p,s in f.items():
            for j,v in T[p[i]]:
                r[p[:i]+(j,)+p[i+1:]]+=s*v
        f={p:v for p,v in r.items() if v}
    return shape,f
def halve(shape,f,i):
    # de Casteljau with a common positive factor 2^n.
    n=shape[i];left=Counter();right=Counter()
    for p,v in f.items():
        j=p[i]
        for k in range(j,n+1):
            t=p[:i]+(k,)+p[i+1:];left[t]+=v*(comb(k,j)<<(n-k))
        for k in range(j+1):
            t=p[:i]+(k,)+p[i+1:];right[t]+=v*(comb(n-k,j-k)<<k)
    return left,right
def check(A,bounds,kind,dimensions=(0,1,2),depth=26,strict=False):
    shape,f=bernstein(A,bounds)
    counts=[0,0]
    def visit(f,bounds,d):
        if min(f.values(),default=0)>=int(strict) and (not strict or len(f)==math.prod(n+1 for n in shape)):
            counts[0]+=1;counts[1]=max(counts[1],d);return
        if d>=depth or max(f.values())<=0:
            raise ValueError((kind,d,[tuple(float(z) for z in v) for v in bounds],shape))
        i=dimensions[d%len(dimensions)]
        a,b=bounds[i];m=(a+b)/2
        for t,v in zip(halve(shape,f,i),((a,m),(m,b))):
            visit(t,bounds[:i]+(v,)+bounds[i+1:],d+1)
    visit(f,bounds,0)
    return counts
def restrict(A):
    return specialize(A,{0:1,2:1})
def check_hessian(A,bounds,limit=18):
    # On every accepted box all six polynomials use a COMMON positive scale and basis.
    # Hence the matrix of coefficients is interpolated by convex combination.
    HH=[derivative(derivative(A,i),j) for i,j in ((0,0),(1,1),(2,2),(0,1),(0,2),(1,2))]
    shape=tuple(max(p[i] for f in HH for p in f) for i in axes)
    controls=[bernstein(f,bounds,shape)[1] for f in HH]
    all_indices=list(itertools.product(*(range(s+1) for s in shape)))
    def positive(f):
        for j in all_indices:
            a,b,c,u,v,w=(x.get(j,0) for x in f)
            if a<=0 or a*b<=u*u or a*b*c+2*u*v*w<=a*w*w+b*v*v+c*u*u:return False
        return True
    count=[0,0]
    def visit(f,d):
        if positive(f):
            count[0]+=1;count[1]=max(count[1],d);return
        assert d<limit,(d,count)
        halves=[halve(shape,v,d%3) for v in f]
        for part in zip(*halves):visit(part,d+1)
    visit(controls,0)
    return count

def cubic(h):return ((128*h-160)*h+48)*h+1
def exact_line():
    a=(0,4,-16,16)
    b=(-16,-144,320,-64)
    c=(-480,1304,-608,96)
    expanded={(0,i,0,k):v for i,row in zip((0,2,4,6,8),(a,b,c,b,a)) for k,v in enumerate(row) if v}
    for pattern in (adjacent,mirror):assert restrict(polynomial(pattern))==expanded
    poly=Counter()
    for i,j in itertools.product(axes,repeat=2):
        poly[i+j]+=b[i]*b[j]-4*a[i]*(c[j]-2*a[j])
    assert {i:v for i,v in poly.items() if v}=={i:256*v for i,v in enumerate([1,48,-160,128])}
    return True

def main():
    assert __debug__
    hmin=Q('0.57886220172689');hmax=hmin+Q('0.00000000000001')
    narrow=(hmin,hmax);wide=(hmin,Q(5,8));full=(0,1)
    assert cubic(hmin)>0>cubic(hmax)
    result=dict(root=[str(hmin),str(hmax)],identity=exact_line())
    u=Q(63,64);v=Q(5,32);w=Q(21,128)
    def y(h):
        a=4*h*(1-2*h)**2;b=-16*(1+9*h-20*h*h+4*h**3)
        return -b/(2*a)
    assert w*w+1/(w*w)<y(hmax)<y(hmin)<v*v+1/(v*v)
    for pattern in patterns:
        A=polynomial(pattern)
        if pattern not in (adjacent,mirror):
            result[pattern]=check(A,keybox([full]*3+[wide]),pattern)
        else:
            far=[]
            domains=[
                ((0,u),full,full),((u,1),full,(0,u)),
                ((u,1),(0,v),(u,1)),((u,1),(w,1),(u,1))]
            for r in domains:far.append(check(A,keybox([*r,wide]),pattern+'/far',(0,1,2),40))
            near=keybox([(u,1),(v,w),(u,1),narrow])
            big=keybox([(u,1),(v,w),(u,1),wide])
            dh=check(derivative(A,3),big,pattern+'/h',(0,1,2,3),18,True)
            pos=check_hessian(A,near)
            result[pattern]=dict(far=far,increasing=dh,convex=pos)
        print('done',pattern,result[pattern],file=sys.stderr,flush=True)
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
