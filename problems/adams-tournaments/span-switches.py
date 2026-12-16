"""Finite checks of the cyclic reconnections and the explicit constants.

This program concerns the combinatorial patterns. Existence of eligible
steps in a large tournament and the inverse count are proved in the paper.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def cyclic(p):
    return dict(zip(p, p[1:]+p[:1]))


def connected(sigma):
    assert set(sigma)==set(sigma.values())
    x=next(iter(sigma))
    seen=set()
    while x not in seen:
        seen.add(x)
        x=sigma[x]
    return len(seen)==len(sigma)


def check(name,n,links,extra=0):
    base=cyclic(list(range(n)))
    after=base | links
    assert len(after)==n+extra and connected(after)
    # Restore the exact original cyclic order from the named cuts.
    back={x:(x+1)%n for x in links if x<n}
    assert {x:y for x,y in after.items() if x<n} | back == base
    assert len(links)<=7
    tests[name]+=1


def routines(n):
    x,y=0,n-1
    check("insert_one",n,{y:n,n:x},1)
    for u in range(1,y):
        for w in range(u+1,y-1):
            check("first_drop",n,{u:w+1,w:x,y:u+1})
    if n>=3:
        check("two_unused",n,{x:y,y:n,n:1,y-1:n+1,n+1:x},2)
    for i,j in combinations(range(1,y-1),2):
        check("two_bands",n,{y:i+1,i:j+1,j:x})
        if i>=2 and j+1<y-1 and j>i+1:
            check("central",n,{x:y,y:j+1,y-1:i+1,j:1,i:x})
    for Y in range(3,n-1):
        for a in range(Y,n):
            b=(a+1)%n
            check("both",n,{0:Y,a:1,Y-1:b})
            check("both_unused",n,{0:Y,a:n,n:1,Y-1:n+1,n+1:b},2)
    if n>=3:
        check("neither_unused",n,{y:n,n:n+1,n+1:n+2,n+2:n+3,n+3:0},4)
    if n>=3:
        check("neither_occupied",n,{y:n,n:n+1,n+1:0},2)


def join_twice(n):
    # The three closing steps replace 0->1, w->w+1, Y-1->Y.
    for Y in range(7,n-1):
        for w in range(3,Y-3):
            x = [0]+list(range(Y,n))
            left = list(range(1,w+1))
            right = list(range(w+1,Y))
            assert min(map(len,(x,left,right)))>=3
            z = cyclic(x)|cyclic(left)|cyclic(right)
            for a in x[1:]:
                for b in left:
                    z1 = z|{a:z[b],b:z[a]}
                    assert connected({i:z1[i] for i in x+left}) and z1[0]==Y
                    for c in x[1:]+left:
                        for e in right:
                            z2 = z1|{c:z1[e],e:z1[c]}
                            assert connected(z2) and z2[0]==Y
                            tails={0,w,Y-1,a,b,c,e}
                            check("join_twice",n,{i:z2[i] for i in tails})


def merge(m,n):
    start=cyclic(list(range(m)))|cyclic(list(range(m,m+n)))
    four=0
    for mask in range(1,(1<<(m*n))-1):
        def value(i,j):
            return mask >> ((i%m)*n+j%n)&1
        found=False
        for i in range(m):
            for j in range(n):
                if value(i,j+1) and not value(i+1,j):
                    out=start|{i:start[m+j],m+j:start[i]}
                    assert connected(out)
                    found=True
                    break
            if found:
                break
        if found:
            continue
        for i in range(m):
            for j in range(n):
                assert value(i,j+1)==value(i+1,j)
        # Try every choice in the four-tail argument on the exceptional matrices.
        for i,k in combinations(range(m),2):
            for j in range(n):
                for l in range(n):
                    if (value(i,j+1) and value(k,l+1) and
                        not value(i,l+1) and not value(k,j+1)):
                        assert not value(k+1,j) and not value(i+1,l)
                        out=start|{i:start[m+j],m+j:start[k],k:start[m+l],m+l:start[i]}
                        assert connected(out)
                        found=True
        assert found
        four+=1
    print("cycles",m,n,"mixed matrices",(1<<(m*n))-2,"need four",four)


def bridge_control():
    # A true cycle giving a wrong upward repair if both unused
    # bridges are drawn from one low band. No sign of a reversal is
    # inferred here. Edges outside the explicit set go downward.
    D = 65536
    X,u,v,Y = 1,2,D,D+1
    b = 1+5*D//8
    p = [X,u]+[1+k*D//16+(k==10) for k in range(1,16)]+[v,Y]
    steps = set(zip(p,p[1:]))
    up = steps | {(X,Y),(X,v),(u,Y),(u,b),(b,v)}
    assert all(i<j for i,j in up)
    assert max(Counter(t for pair in up for t in pair).values())==4
    def beats(i,j):
        return (i,j) in up if i<j else i>j and (j,i) not in up
    # Check all cuts using the endpoints at which the crossing set changes.
    peak=0
    for c in {i for edge in up for i in edge}:
        live={(i,j) for i,j in up if i<=c<j}
        assert len(live & steps)<=1
        assert all(i in (X,u) if c<b else j in (v,Y) for i,j in live-steps)
        if any(len({x for e in choice for x in e})==6 for choice in combinations(live,3)):
            peak=3
    assert peak==3
    def actual(word):
        return len(set(word))==len(word) and all(beats(i,j) for i,j in cyclic(word).items())
    assert actual(p+[b])
    assert D//16<=max(j-i for i,j in steps)<D//8
    assert all(not beats(a,u) and not beats(v,c) for a,c in ((Y,b),(b,X)))
    unused=[i for i in range(X+D//4,X+3*D//8+1) if i not in p+[b]]
    assert all(beats(b,i) for i in unused)
    i,j=X+D//4+3,X+11*D//16+3
    assert X+D//4 < i < X+D//2 < j < X+3*D//4
    assert actual([X,Y,i]+p[1:-1]+[j,b])
    print("midpoint repair",D,"incompatible low bridges",len(unused),
          "valid bridges",i,j)



def constants():
    # Normalize by t >= 65536 d, using d >= 1.
    d=one=F(1,65536)
    q=F(1,256)
    assert q>=8*d+6*one
    assert F(1,1024)+2*one<=q/2
    assert (F(1,12)-one)/2-2*q-2*d>=F(1,32)
    assert (F(1,6)-one)/2-2*q-4*d>=F(1,16)
    assert (F(1,16)-2*one)*(F(1,16)-3*one)/2>=F(1,1024)
    assert q+5*one<=F(1,128)
    assert 1024*(one**2+F(1,128)**2)<=F(1,8)
    assert 2*(6144+192)*4<=3*2**15
    assert F(1,8)-3*one-5*d-2*q>2*d
    assert F(1,4)-one-20*d>0
    assert 16*d>6*d+one and 1-8*one-10*d>0
    assert 2*11**7 * 16 * factorial(7)*22 < 2**48
    assert 16*2**96 +4 < 2**101
    assert 20+10*60<640
    assert 101+19*60+5*60*59==18941<40*640
    assert 101+14*20+5*20**2==2381<5*477
    assert 2*5*20+14==214 and 477<23**2
    print("band, inverse and iteration inequalities passed")


def crossing_test():
    # A piece has two labels below and two above a fixed cut. The
    # internal upward arcs use one matching and all other upward
    # arcs are from starts to ends. They prescribe the forbidden joins.
    for d in (1,2,4,8):
        k=8*d+6
        forbidden={(k-1,0)}
        for i in range(k):
            for t in range(1,d+1):
                j=(i-t)%k
                if i!=k-1 and j!=0:
                    forbidden.add((i,j))
        assert max(Counter(a for a,b in forbidden).values())<=d
        assert max(Counter(b for a,b in forbidden).values())<=d
        def bad(order):
            return set(cyclic(order).items()) & forbidden
        a=list(range(k))
        assert bad(a)=={(k-1,0)}
        good=0
        for j in range(2,k-1):
            order=a[:]
            order[0],order[j]=order[j],order[0]
            if bad(order):
                continue
            good+=1
            assert len(set(cyclic(a).items())-set(cyclic(order).items()))==4
            preimages=[]
            for u,v in forbidden:
                out=order[:]
                z=(out.index(u)+1)%k
                w=out.index(v)
                out[z],out[w]=out[w],out[z]
                if bad(out)=={(u,v)}:
                    preimages.append(out)
            assert a in preimages and len(preimages)<=k*d
        assert 2*good>=k
        print("crossings",k,"degree",d,"permitted swaps",good)


def gap_test():
    # Categories are below, inside and above the open middle interval.
    # In every gap of a word between interior occurrences find a step
    # with a tail above the lower and a head below the upper boundary.
    trials=0
    for n in range(2,10):
        for word in product(range(3),repeat=n):
            where=[i for i,v in enumerate(word) if v==1]
            if not where:
                continue
            edges=[]
            for a,b in zip(where,where[1:]+[where[0]+n]):
                i=next(j for j in range(a,b) if word[(j+1)%n]<2)
                assert word[i%n]>0
                edges.append(i%n)
            assert len(set(edges))==len(where)
            trials+=1
    print("cyclic gap tests",trials)



def shift_test():
    count=0
    for length in range(3,9):
        for r in range(1,12):
            for inside in range(1,1<<length):
                for other in range(1,1<<length):
                    if inside.bit_count()+other.bit_count()<=length:
                        continue
                    assert any(inside>>j & other>>((j-r)%length) & 1
                               for j in range(length))
                    count+=1
    print("cyclic shifts",count)


tests=Counter()
constants()
crossing_test()
gap_test()
bridge_control()
shift_test()
for n in range(2,19):
    routines(n)
    if n<=14:
        join_twice(n)
print("cyclic reconnections",sum(tests.values()))
for name in sorted(tests):
    print(name,tests[name])
for m,n in ((3,3),(3,4),(3,5),(4,4)):
    merge(m,n)
