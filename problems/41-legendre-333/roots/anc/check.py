"""Independent tests of cyclic translates at lengths 9, 13 and 21."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt

if not __debug__: raise SystemExit("Run without -O")
def rot(x,j): return x[-j:]+x[:-j]
def shift(v,j): return tuple(rot(x,j) for x in v)
def neg(x): return tuple(-t for t in x)
def reverse(x): return (x[0],)+x[:0:-1]
def J(v): return neg(reverse(v[1])),reverse(v[0])
def add(v,w): return tuple(tuple(a+b for a,b in zip(x,y)) for x,y in zip(v,w))
def inner(v,w): return sum(a*b for x,y in zip(v,w) for a,b in zip(x,y))
def moment(x): return sum(i*a for i,a in enumerate(x))%len(x)
def least(x): return min(rot(x,j) for j in range(len(x)))
def delta(x,j): return tuple(a-b for a,b in zip(rot(x,j),x))
def gram(v): return tuple(inner(v,shift(v,j)) for j in range(len(v[0])))

# Gauss-Jordan row space, independent of the Fourier factorization.
def space(rows,p):
    a=[[t%p for t in row] for row in rows]
    r=0
    for j in range(len(a[0])):
        k=next((i for i in range(r,len(a)) if a[i][j]),None)
        if k is None: continue
        a[r],a[k]=a[k],a[r]
        s=pow(a[r][j],-1,p)
        a[r]=[s*t%p for t in a[r]]
        for i,b in enumerate(a):
            if i!=r and b[j]: a[i]=[(u-b[j]*v)%p for u,v in zip(b,a[r])]
        r+=1
    return tuple(map(tuple,a[:r]))

def span(v,p):
    return space((x+y for u in (v,J(v)) for x,y in
                  (shift(u,j) for j in range(len(v[0])))),p)

# All bounded integer words, pruned only by Cauchy-Schwarz.
def bank(n,budget,target=0):
    if n==1:
        if target*target<=budget: yield (target,)
        return
    for a in range(-isqrt(budget),isqrt(budget)+1):
        r=budget-a*a
        if (target-a)**2<=(n-1)*r:
            for z in bank(n-1,r,target-a): yield (a,)+z

# Independent sign check by intersections of sets of positive positions.
def direct(n):
    p=(n+1)//2
    words=defaultdict(list)
    for subset in combinations(range(n),p):
        s=set(subset)
        key=tuple(len(s & {(i+j)%n for i in s}) for j in range(1,(n+1)//2))
        words[key].append(delta(tuple(int(i in s) for i in range(n)),1))
    return {(x,y) for k,X in words.items()
            for x,y in product(X,words.get(tuple(p-t for t in k),()))}

def nine():
    words=defaultdict(list)
    for x in bank(9,10):
        c=tuple(sum(a*b for a,b in zip(x,rot(x,j))) for j in range(5))
        words[c].append(x)
    roots=set()
    for a,X in words.items():
        for b,Y in words.items():
            if a[0]+b[0]!=10 or any((s+t)%5 for s,t in zip(a,b)): continue
            g=tuple(s+t for s,t in zip(a,b))
            assert sorted(g[1:])==[-5,0,0,0]
            roots.update(product(X,Y))
    passed={(x,y) for x,y in roots if moment(x)==moment(y)==5 and inner((x,y),shift((x,y),1))}
    assert passed==direct(9)
    assert len(roots)==31752 and len(passed)==972
    print('n=9 integer vectors, normalized signs, simultaneous translation classes',
          len(roots),len(passed),len(passed)//9)
    codes=defaultdict(list)
    while roots:
        v=next(iter(roots))
        orbit={shift(w,j) for u in (v,J(v)) for w in (u,tuple(map(neg,u))) for j in range(9)}
        assert len(orbit)==36 and orbit<=roots
        roots-=orbit
        codes[span(v,5)].append(gram(v).index(-5))
    assert all(sorted(steps)==([3] if len(C)==6 else [1,2,4]) for C,steps in codes.items())
    restricted={C for C in codes if len(C)==6}
    full={C for C in codes if len(C)==8}
    assert (len(restricted),len(full),len(codes))==(126,252,378)
    assert len({span(v,5) for v in passed})==108
    # The other factor consists of period-three words. Enumerate it directly.
    per=[(a,b,(-a-b)%5)*3 for a,b in product(range(5),repeat=2)]
    comps={span(v,5) for v in product(per,repeat=2)
           if any(v[0]+v[1]) and all(z%5==0 for z in gram(v))}
    assert len(comps)==6 and all(len(C)==2 for C in comps)
    extensions={space(R+D,5):R for R,D in product(restricted,comps)}
    assert len(extensions)==756 and full<=extensions.keys()
    counts=Counter(extensions[C] for C in full)
    assert all(counts[R]==2 for R in restricted)
    print('n=9 full and singular-only codes, full extensions per restriction (count, frequency)',
          len(full),len(extensions)-len(full),sorted(Counter(counts[R] for R in restricted).items()))

# Compute in the quotient by Phi_13 using representatives with final coordinate zero.
def thirteen():
    def mul(a,b):
        c=[0]*13
        for i,u in enumerate(a):
            for j,v in enumerate(b): c[(i+j)%13]+=u*v
        return tuple((t-c[-1])%7 for t in c)
    one=(1,)+(0,)*12
    def power(a,m):
        r=one
        for bit in bin(m)[2:]:
            r=mul(r,r)
            if bit=='1': r=mul(r,a)
        return r
    q=7**6
    h=power((5,1,1)+(0,)*10,q-1)
    assert power(h,q+1)==one and power(h,9050)==rot(one,7)
    assert all(power(h,(q+1)//l)!=one for l in [2,5,13,181])
    short={least(x) for x in bank(13,6) if moment(x)==7}
    sizes=Counter(sum(a*a for a in x) for x in short)
    assert sizes=={2:1,4:25,6:214}
    pairs=direct(13)
    reps={(least(x),least(y)) for x,y in pairs}
    graphs=set()
    for x,y in reps:
        if sum(a*a for a in x)>6: x,y=J((x,y))
        assert least(x) in short and moment(y) in (6,7)
        f=mul(y,power(x,q*q-2))
        assert mul(f,reverse(f))==(6,)+(0,)*12
        lift=mul(f,x)
        assert tuple((z+sum(lift)+3)%7-3 for z in lift)==y
        graphs.add(least(tuple((z+sum(f))%7 for z in f)))
    assert len(pairs)==7098 and len(reps)==len(graphs)==42
    print('n=13 pairs, independent translation classes, graph classes, short counts',
          len(pairs),len(reps),len(graphs),sorted(sizes.items()))

def twenty_one():
    a=(0,1,2,3,4,7,8,10,12,13,17)
    b=(0,1,2,3,5,6,8,9,12,14,16)
    def root(j): return tuple(delta(tuple(int(i in s) for i in range(21)),j) for s in (a,b))
    x,y=J(root(7)),root(3)
    assert all(inner(shift(x,j),y)==0 for j in range(21))
    z=add(J(x),y)
    assert gram(z)==tuple(22 if i==0 else -11 if i in (4,17) else 0 for i in range(21))
    w=z
    for j in range(1,16): w=add(w,shift(z,4*j%21))
    assert w==shift(tuple(map(neg,root(1))),3)
    A,B=span(x,11),span(y,11)
    joined=space(A+B,11)
    off=space(A+span((y[0],rot(y[1],1)),11),11)
    assert (len(A),len(B),len(joined))==(14,18,20)
    assert joined==span(root(1),11) and len(off)>20
    print('n=21 ranks of both restrictions, their union, and a mismatched union',
          len(A),len(B),len(joined),len(off))

def boundaries():
    cw=gram(((1,-1,0)*3,(0,)*9))
    assert cw==(6,-3,-3)*3     # p dividing n invalidates rigidity
    w=tuple(tuple(int(i in s)-int(i==0) for i in range(21))
            for s in [(1,2,3,13,20),(1,2,7,9,10)])
    assert gram(w)==(12,)+(1,)*20
    for step in (1,8):
        v=tuple(delta(x,step) for x in w)
        assert all(sum(x)==0 for x in v) and v[0][0]==2
        assert gram(v)==tuple(22 if i==0 else -11 if i in (step,21-step) else 0
                             for i in range(21))
        mu=tuple(map(moment,v))
        assert mu==((4,4) if step==1 else (11,11))
        print('n=21 step, moments, c(1), first entry',step,mu,gram(v)[1],v[0][0])

if __name__=='__main__':
    boundaries()
    nine()
    thirteen()
    twenty_one()
