"""Reproduce the numerical and finite cross-checks for dimension eight, directly on matrix and list examples."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

def K(m,z):
    # Coefficients by multiplying m linear factors, including zero and leading terms.
    poly=[1]
    for t in [4]*z+[-1]*(m-z):
        poly=[x+t*y for x,y in zip(poly+[0],[0]+poly)]
    return poly

rows=[
    (3,5,[4],{},40),
    (4,7,[4,30],{},120),
    (5,9,[4,255],{},304),
    (5,9,[224,-220,280],{},364),
    (5,10,[700,-680,680],{},196),
    (6,11,[1560,-1550,1610],{},925),
    (6,12,[-1350,2900,-3600,3300],{5:Q(7,4)},580),
    (6,13,[4,0,60,1090,-3684,8180],{},425),
    (7,13,[64,2200,-4400,6600],{},2530),
    (7,14,[32100,-32000,32000,-29100,20650],{},1647),
    (7,15,[-1900,4700,-10000,19250,-29900,33700],{7:Q(5,16)},933),
    (8,16,[2106,29280,-58550,88060,-104660,85890],{},5002),
    (8,17,[-45370,95920,-167350,238800,-255640,162800],
     {7:5,8:2,9:Q(1,3)},3396)
]

def certificates():
    print('CERTIFICATES')
    for n,m,a,c,expected in rows:
        d=len(a)
        k=m-n
        assert all(x>=0 for x in c.values())
        moments=[comb(m,j)*(5**(k-j)-1)//4 for j in range(d)]
        base=Q(4**m-sum(t*r for t,r in zip(a,moments))
               -sum(Q(v*K(m,m)[l],4) for l,v in c.items()),5**k)
        gaps=[]
        for z in range(m-4+1):
            h=K(m,z)
            loss=max(-((-1)**(m-z))*t*(4**z) for t in (-1,4))
            assert loss==4**(z+(m-z)%2)
            gaps.append(sum(t*comb(z,j) for j,t in enumerate(a))
                        -sum(v*h[l] for l,v in c.items())-loss)
        print((n,m,d),'moments',moments,'base',base,'floor',base//1,
              'gaps',','.join(map(str,gaps)))
        assert base//1==expected
        if (n,m)==(5,10):
            assert gaps==[699,4,4,444,1804,4,2724]
            assert moments==[781,1560,1395]
        if m<17:
            assert min(gaps)>=0
        else:
            assert 3*base==Q(19903252622,1953125)
            actual=[(3*t)//5**k for t in gaps]
            assert actual==[0]*9+[3,9,35,-31,-54]
            print('correction floors for 3N',actual)
            assert base-2040//3>2716
            assert actual[9:]==[3,9,35,-31,-54]

def branches():
    print('LEXICOGRAPHIC AND BRANCH CHECKS')
    for n,d,l,target in [(3,4,4,24),(3,5,4,14),(5,7,5,96),
                         (7,7,8,1728),(7,6,8,2560),(8,10,7,1536)]:
        v=[x for x in product(range(3,-1,-1),repeat=n) if sum(x)<=d][l-1]
        b=4**n-sum(t*4**(n-i-1) for i,t in enumerate(v))
        print((n,d,l),v,b)
        assert b==target
    N=[1,3,8,24,64,192,512,1536,4096]
    R=[1,2,4,12,32,96,256,768,2048]
    for m in range(2,9):
        for j in range(1,m):
            assert N[j]*N[m-j]>=N[m]
            assert min(R[j]*N[m-j],N[j]*R[m-j])>=R[m]
    assert min(12*16,196)>=192
    assert min(288*2,580,32+11*48)==560 > N[6]
    assert min(3*192,24*24,288*2,580,12*48)==576
    assert min(96*16,768*2,11*144+96,24*48+16*32,224*6+64*4,1024+6*192//2,1647)==1536
    assert min(96*3,192*2,288,(96-16)*4,36*8,12*24,10*64//2-16,425)==288
    assert min(768,(288-64)*4,96*8,(36-4)*24,11*288//4,2*10*192//5,933)==768
    strict=[None,4,12,36,96,288,768]
    loose=[None]
    for s in range(1,7):
        loose.append(min([strict[s]]+[N[j]*loose[s-j] for j in range(1,s)]))
    assert loose[1:]==[4,12,32,96,256,768]
    print('2s-1 non-strict',loose[1:])
    print('16 split', [N[j]*N[8-j] for j in range(1,8)])
    print('17 split', [R[j]*N[8-j] for j in range(1,8)])
    c16=[(a-c)*N[9-s]//4+c*R[8-s] for s,a,c in
         ((2,12,1), (3,40,16), (4,120,64))]
    c16.extend([304*16,925*6-256*2,min(2304,2*1024+2*192,2530)*2])
    c17=[(a-4**(s-2))*R[9-s]//4 for s,a in enumerate([12,40,120,364],2)]
    c17.extend([1728+3*256,(925-256)*4])
    print('16 one short, s=2,3,4,5,6,7',c16)
    print('17 one short, s=2,3,4,5,7,6',c17)
    assert min(c16)>4096 and min(c17)>2048
    h=[Q(2*10*768+3*2048,5),Q(2*10*768-8*256,3)]
    print('h nonzero polynomial, h identically zero',*h)
    assert 2560+3*512==4096 and 2*10*512//5==2048 and min(h)>4096

def fibers():
    print('FIBERS')
    cases=Counter()
    for t in product(range(5),repeat=5):
        pattern=tuple(sorted(Counter(t).values(),reverse=True))
        h=sum(t)%5
        e=5-len(pattern)
        C=sum(comb(i,2) for i in pattern)
        assert 5*e>=2*C+3*(h!=0)
        if h==0:
            assert 3*e>=2*C-8*(e==4)
        assert 2*e>=C-2*(e==4)
        cases[pattern,bool(h)]+=1
    print('five-tuple patterns and nonzero sum',sorted(cases.items()))
    lines=Counter()
    # Translate two nonparallel lines to the coordinate axes.
    for offsets in product(range(5),repeat=4):
        count=sum(all((y-i*x)%5!=b for i,b in enumerate(offsets,1))
                  for x,y in product(range(1,5),repeat=2))
        assert (count==0 if not any(offsets) else count>=4)
        lines[count]+=1
    print('six lines after translation',sorted(lines.items()))

def normalize(v):
    x=next((t for t in v if t),0)
    return tuple((t*pow(x,-1,5))%5 for t in v) if x else v

def supports():
    print('SUPPORT PAIRS')
    # For a two-dimensional span, diagonal rescaling makes the first
    # word constant on its support, the second constant off the overlap
    # and 1 at the first shared position.
    for t in (0,1,2):
        for r in (range(1,5) if t==2 else [1]):
            m=8-t
            a=(1,)*4+(0,)*(m-4)
            b=(0,)*(4-t)+(1,r)[:t]+(1,)*(4-t)
            w=Counter(sum((s*x+u*y)%5!=0 for x,y in zip(a,b))
                      for s,u in [(1,k) for k in range(5)]+[(0,1)])
            print('overlap, ratio',t,r,'spectrum',sorted(w.items()))
            if t==2:
                assert w[4] in (2,3) and w[6]>=comb(w[4],2)
            elif t==1:
                assert w=={4:2,6:1,7:3}
            else:
                assert w=={4:2,8:4}
    # Fix the all-ones vector and the 4+4 partition. A 3-dimensional
    # extension is a line in the 6-dimensional quotient. Use coordinates
    # 0 and 4 as anchors, with all entries taken modulo 5.
    def quotient(x):
        return normalize(tuple((x[i]-x[i//4*4])%5 for i in (1,2,3,5,6,7)))
    classes=Counter()
    for subset in combinations(range(1,8),3):
        half={0,*subset}
        classes[quotient([int(i in half) for i in range(8)])]+=1
    assert classes.pop((0,)*6)==1
    extensions=[x for x in product(range(5),repeat=6) if any(x) and x==normalize(x)]
    hist=Counter(1+classes[u] for u in extensions)
    assert hist=={1:3872,2:34}
    print('all 3906 possible three-dimensional extensions by partition count',sorted(hist.items()))

def invert(incidence):
    m=len(incidence)-1
    values=[]
    for size,total in enumerate(incidence):
        values.append(total-sum(v*comb(m-w,size-w) for w,v in enumerate(values)))
    assert min(values)>=0
    return values

def subset_check(rows,offsets,show=True):
    # Enumerate subsets, count supported projective lines via rank and
    # invert the binomial transform. The slopes are the first n columns.
    # The augmented last column detects consistency of each subsystem.
    n,m=len(rows[0]),len(rows)
    U=[list(v)+[c] for v,c in zip(rows,offsets)]
    assert len(U)==m and all(len(v)==n+1 for v in U)
    basis=[None]*n
    maxm=[0]*(n+1)
    rel=[0]*(m+1)
    rel0=[0]*(m+1)
    ev=[0]*(m+1)
    count=0
    def visit(start,size,rank,ok):
        nonlocal count
        maxm[rank]=max(maxm[rank],size)
        if ok:
            count+=(-1)**size*5**(n-rank)
        rel[size]+=(5**(size-rank)-1)//4
        rel0[size]+=(5**(size-rank-int(not ok))-1)//4
        ev[m-size]+=(5**(n-rank)-1)//4
        for i in range(start,m):
            x=U[i].copy()
            for j in range(n):
                if x[j]:
                    if basis[j] is None:
                        a=pow(x[j],-1,5)
                        basis[j]=[t*a%5 for t in x]
                        visit(i+1,size+1,rank+1,ok)
                        basis[j]=None
                        break
                    for h in range(j+1,n+1):
                        x[h]=(x[h]-x[j]*basis[j][h])%5
            else:
                visit(i+1,size+1,rank,ok and x[n]==0)
    visit(0,0,0,True)
    assert maxm[n]==m, 'subset_check needs full column rank'
    A,Z,B=map(invert,(rel,rel0,ev))
    assert sum(A)==(5**(m-n)-1)//4 and sum(B)==(5**n-1)//4
    assert all(z<=a for a,z in zip(A,Z))
    assert 5**(m-n)*count==4**m+sum((-1)**i*4**(m-i)*(5*Z[i]-A[i]) for i in range(m+1))
    d=next(i for i,v in enumerate(B) if v)
    assert d==m-maxm[n-1]
    for j in range(d):
        assert sum(comb(m-i,j)*A[i] for i in range(m+1))==comb(m,j)*(5**(m-n-j)-1)//4
    for l in range(1,m+1):
        assert 4*sum(K(m,m-i)[l]*A[i] for i in range(m+1))+K(m,m)[l]==4*5**(m-n)*B[l]
    if show:
        print('ranks, sizes',maxm,'d',d,'count',count)
        print('relations',A)
        print('evaluations',B)
    return count,A,maxm

def full_rank(rows):
    U=list(rows)
    n=len(U[0])
    for i in range(n):
        y=next((v for v in U if v[i]),None)
        if y is None:
            return False
        U.remove(y)
        U=[tuple((v[j]*y[i]-v[i]*y[j])%5 for j in range(n)) for v in U]
    return True

def direct(rows,offsets):
    n=len(rows[0])
    assert rows[:n]==identity(n)
    grid=[[a for a in range(5) if a!=v] for v in offsets[:n]]
    cuts=[[[(i,t) for i,t in enumerate(v) if t],c] for v,c in zip(rows[n:],offsets[n:])]
    return sum(all(sum(x[i]*t for i,t in v)%5!=c for v,c in cuts) for x in product(*grid))

def identity(n):
    return [tuple(int(i==j) for i in range(n)) for j in range(n)]

extra17=[
    (4,4,4,0,0,0,0,0),(4,4,0,4,0,0,0,0),(1,1,0,0,4,0,0,0),
    (2,3,0,3,3,1,0,1),(3,1,1,3,4,1,1,0),(3,0,4,1,0,1,1,1),
    (0,2,0,1,2,1,2,2),(4,2,1,4,1,1,2,3),(4,3,2,3,3,1,3,2)
]

def examples():
    print('ACTUAL LISTS')
    four=[]
    for i in range(0,8,2):
        four.extend([(0,)*i+(1,b)+(0,)*(6-i) for b in (1,4)])
    delete=(3,1,0,0,0,0,0,0)
    assert direct(identity(8)+four,[0]*16)==4096
    assert direct(identity(8)+four+[delete],[0]*17)==2048
    print('four blocks, with and without the last hyperplane',4096,2048)
    M=identity(8)+extra17
    c=[3,1,4,1,0,2,0,3,4,2,0,4,1,2,0,4,0]
    for j in range(9):
        test=extra17[:j]+extra17[j+1:]
        if full_rank(test):
            print('independent output list by dropping extra position',j+1)
            break
    else:
        raise AssertionError('No second basis')
    count,A,maxm=subset_check(M,c)
    assert maxm[0]==0 and maxm[1]<=1 and maxm[7]<=11
    assert all(maxm[j]<=2*j-2 for j in range(2,8))
    assert A[8]+A[7]+2*A[6]>=2*comb(A[4],2)
    assert 54*A[4]+35*A[5] <= 2040+24*A[6]+9*A[7]+3*A[8]
    assert 3*count > 10190+3*A[8]+9*A[7]+35*A[6]-31*A[5]-54*A[4]
    print('seventeen, weighted incidence',54*A[4]+35*A[5],
          '<=',2040+24*A[6]+9*A[7]+3*A[8])
    assert direct(M,c)==count and count>=2717
    print('direct agrees, packing',A[8]+A[7]+2*A[6],'>=',2*comb(A[4],2))
    # The first five axes and the first three extra labels have four
    # consecutive pairs summing to H,-H,-H,H, respectively.
    cells=[(0,1),(2,8),(3,9),(4,10)]
    S=set(sum(cells,()))
    def relation(indices):
        return all(sum(M[i][j] for i in indices)%5==0 for j in range(8))
    hits=[set(t) for t in combinations(sorted(S),4) if 0 in t and relation(t) and relation(S-set(t))]
    assert len(hits)==2
    print('one weight-eight relation from two different pairs of halves',[tuple(sorted(t)) for t in hits])

extra16=[
    (0,3,1,4,4,2,4,0),(1,4,2,2,3,2,0,0),(0,4,4,1,2,2,4,0),(1,1,3,3,3,2,4,0),
    (3,4,1,3,3,3,0,1),(4,2,2,3,1,4,0,1),(2,1,3,3,3,0,4,1),(1,3,4,1,3,3,1,1)
]
def check_h():
    print('ELEVEN INSIDE, FIVE OUTSIDE')
    for name,slope,delta in [('zero',0,0),('one',0,1),('one-x1',1,1)]:
        output=extra16[:-1]+[(1+slope,)+extra16[-1][1:]]
        c=[3,1,4,1,0,2,0,3,4,2,0,4,1,2,0,(4+delta)%5]
        assert full_rank(output)
        by_subsets,_,cap=subset_check(identity(8)+output,c,False)
        assert cap==[0,1,2,3,5,6,8,11,16]
        pairs=Counter()
        total=nonzero=same=inside=0
        grid=[[a for a in range(5) if a!=b] for b in c[:7]]
        for y in product(*grid):
            forbidden=[(b-sum(a*t for a,t in zip(row,y)))%5 for row,b in zip(output,c[8:])]
            if 0 in forbidden[:4]:
                continue
            inside+=1
            values=[c[7]]+forbidden[4:]
            h=sum(values)%5
            assert h==(delta-slope*y[0])%5
            nonzero+=bool(h)
            e=5-len(set(values))
            same+=e==4
            total+=e
            for i,j in combinations(range(5),2):
                pairs[i,j]+=values[i]==values[j]
        assert min(pairs.values())>=768
        assert nonzero>=2048 if name!='zero' else same<=256
        assert total==by_subsets and total>=4096
        print(name,'inside',inside,'smallest pair',min(pairs.values()),
              'nonzero h',nonzero,'coincident',same,'count',total)

if __name__=='__main__':
    certificates()
    branches()
    fibers()
    supports()
    examples()
    check_h()
