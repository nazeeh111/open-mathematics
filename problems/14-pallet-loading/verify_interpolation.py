from itertools import product
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")

def bound(p,q,e):
    return 2*p*q+((p%2)*(q%2) if e else 2-p-q-(p+q)%2)

def cases():
    for p,u,m,e in product(range(1,7),range(1,7),range(3),range(2)):
        q=u+2*m
        if p<3 and q>p:continue
        c=int(not e and p%2 and q%2)
        if c and m==0:yield p,u,m,e,1,0
        for s in range(4):
            if 4*m+s+c<bound(p,q,e)-bound(p-1,q,e):yield p,u,m,e,0,s

def sample(p,u,m,e,a,s):
    q=u+2*m;X=2*p+1+e;Y=2*q+1+e;z=4*m
    t=2*(bound(p,q,e)-(0 if a else z+s+int(not e and p%2 and q%2)))+e
    def w(i,j):
        if i*j==0:return 0
        if i==X:return j%2
        if j==Y:return i%2
        if i<=2 and j<=z:return 0
        bit=(1+(i+j+a)//2)%2
        if (s%2 or (s==2 and z==0)) and (i,j)==(1,z+3):bit^=1
        if s>=2 and (i,j)==(3,z+1+int(z==0 and s==3)):bit^=1
        return bit
    H=[[w(i,j)^w(i,j+1) for i in range(X+1)] for j in range(Y)]
    V=[[w(i,j)^w(i+1,j) for i in range(X)] for j in range(Y+1)]
    B=[[(H[j][i]^H[j][i+1])*(-1)**(H[j][i]+V[j][i])
        for i in range(X)] for j in range(Y)]
    assert sum(map(sum,B))==t+1
    assert all(sum(row)%2 for row in B) and all(sum(c)%2 for c in zip(*B))
    def transpose(mat):return list(map(list,zip(*mat)))
    def labels(B):
        # Signed walk, followed by the exterior pair adjustments.
        W,D=len(B[0]),len(B)
        L=[[None]*W for _ in range(D)]
        count=0
        for j in range(D):
            for i in (range(W-1,-1,-1) if j%2 else range(W)):
                if B[j][i]:
                    L[j][i]=min(count,count+B[j][i])
                    count+=B[j][i]
        for j,b in ((0,1),(D-1,D-2)):
            occ=[i for i,v in enumerate(B[j]) if v]
            direction=-1 if bool(b%2)^bool(j) else 1
            for x in range(1,len(occ),2):
                i,h=occ[x],occ[x+direction]
                L[j][h]=L[j][i]=L[b][i]
        return L
    L=labels(B);K=transpose(labels(transpose(B)))
    for j in range(0,z,4):K[j][2]=K[j+2][2]=K[j+2][3]
    def jump(B,H,V,L):
        # Signed seam jumps. At the top add one endpoint mass for odd D.
        W,D=len(B[0]),len(B)
        J=[]
        for j in range(D+1):
            ds=Counter()
            if j==D and D%2:ds[t+1]+=1
            row=[]
            for i in range(W+1):
                signs=[(v,d) for d,v in ds.items() if v]
                assert len(signs)<=1 and all(abs(v)==1 for v,d in signs)
                row.append(signs[0] if signs else (0,0))
                if i==W:break
                for r in (j-1,j):
                    if 0<=r<D and B[r][i]:
                        ds[L[r][i]+(V[r][i]^(r<j))]+=(-1)**(H[r][i]+(r<j))
            J.append(row)
        return J
    A=jump(B,H,V,L)
    D=transpose(jump(transpose(B),transpose(V),transpose(H),transpose(K)))
    # Each record holds M,h,v,two jump signs,K,L,two jump sites,t.
    F={}
    for j in range(-1,Y+1):
        for i in range(-1,X+1):
            occ=int(0<=i<X and 0<=j<Y and B[j][i]!=0)
            if occ:k,l,h,v=K[j][i],L[j][i],H[j][i],V[j][i]
            else:k,l,h,v=0,0,0,0
            if i>=0 and j>=0:(g,x),(f,y)=A[j][i],D[j][i]
            else:g,x,f,y=0,0,0,0
            F[i,j]=(occ,h,v,g,f,k,l,x,y,t)
    return F

def samples(p,u,m,e,a,s):
    out={}
    for i,j,k in product(range(1+(p>=5)),range(1+(u>=5)),range(1+(m>=2))):
        out[i+2*j+4*k]=sample(p+2*i,u+2*j,m+k,e,a,s)
    return out


# Adjacent positions chosen in a template, adding the wrap between copies.
def edges(length,starts):
    for i in range(-1,length):
        yield i,False
        if i-3 in starts:yield i,True

def factor(i,start,wrap,side):
    # Each term (coefficient, expansion, translation) refers to one sample.
    # Tensor over the active axes. Translation is in units of a period.
    zero=((1,0,0),)
    if wrap and i==start+3:
        # End of one copy then start of the next, total copies 2+before+after.
        return (((1,1,0),),
                ((1,1,1-side),(-1,0,-side)),
                ((1,1,-side),(-1,0,-side)))
    if start<=i<start+3:
        return (zero,((1,1,1),(-1,0,0)),((1,1,0),(-1,0,0)))
    return (zero,((1,1,int(i>=start+3)),(-1,0,0)))

def evaluate(samples,groups,i,j,wx,wy,dx,dy):
    factors=[factor(i,z,wx,dx) if k==0 else factor(j,z,wy,dy) for k,z in groups]
    F=None
    vectors=[]
    for term in product(*factors):
        coeff=[0]*5
        for choices in product(*term):
            x=i+dx;y=j+dy;sgn=1;mask=0
            for (k,_),(sign,expanded,shift) in zip(groups,choices):
                sgn*=sign;mask|=expanded<<k
                if k==0:x+=4*shift
                else:y+=4*shift
            val=samples[mask][x,y]
            if F is None:F=val[:5]
            assert val[:5]==F,('state',x,y,mask)
            for l,a in enumerate(val[5:]):coeff[l]+=sgn*a
        vectors.append(coeff)
    return (*F,*map(tuple,zip(*vectors)))

def add(x,c):return (x[0]+c,*x[1:])
def le(x,y):return all(a<=b for a,b in zip(x,y))
def ge0(x):return min(x)>=0

def seam(A,C,D,w,j,i,M,N):
    # C -> D through A and C, with w=0 horizontal, w=1 transposed.
    M1=M-1;N1=N-1
    f=3+w;h=1+w;v=2-w;l=6-w;x=7+w
    t=D[9];top=add(t,1);zero=(0,)*len(t)
    if i==-1:
        assert D[f]==(j==N1 and N%2==1)
        if D[f]:assert D[x]==top
    if i==M1:
        assert D[f]==int(j==-1)-int(j==N1 and N%2==0)
        if D[f]:assert D[x]==(zero if j==-1 else top)
    if j==-1:assert D[f]>=0
    if j==N1:assert D[f]*(-1)**(N+1)>=0
    if D[f]:assert ge0(D[x]) and le(D[x],top)
    if i<0:return
    terms=Counter()
    terms[C[x]]+=C[f];terms[D[x]]-=D[f]
    if C[0]:terms[add(C[l],C[v])]+=(-1)**C[h]
    if A[0]:terms[add(A[l],1-A[v])]-=(-1)**A[h]
    assert not any(terms.values()),('failed transition',w,i,j,terms)

def verify_quad(A,B,C,D,i,j,X,Y,stats):
    assert A[9]==B[9]==C[9]==D[9]
    t=A[9]
    if A[0]:
        for z,b,pos in [(A[5],A[1],i),(A[6],A[2],j)]:
            assert ge0(z) and le(z,t),('label',z,t)
            assert (z[0]+b+pos)%2==0 and all(k%2==0 for k in z[1:])
        if B[0]:assert le(A[5],B[5])
        if C[0]:assert le(A[6],C[6])
    seam(A,C,D,0,j,i,X,Y)
    seam(A,B,D,1,i,j,Y,X)
    if 0<=i<X-1 and 0<=j<Y-1:
        assert D[3]*D[4]>=0
        if not D[3] and not D[4]:
            for left,right,low,high in ((A,D,A,D),(C,B,B,C)):
                if left[0] and right[0]:
                    stats['opposed']+=1
                    assert left[1]+right[1]==low[2]+high[2]==1
                    assert le(left[5],right[5]) or le(low[6],high[6])
    stats['windows']+=1

def verify(c,stats):
    p,u,m,e,a,s=c
    Y=2*u+4*m+1+e;X=2*p+1+e
    groups=[(k,z) for k,z,b in [(0,5,p>=5),(1,4*m+5,u>=5),(2,4,m>=2)] if b]
    arrays=samples(*c)
    stats['samples']+=len(arrays)
    for i,wx in edges(X,[z for k,z in groups if k==0]):
        for j,wy in edges(Y,[z for k,z in groups if k!=0]):
            corners=[(0,0),(1,0),(0,1),(1,1)]
            A,B,C,D=(evaluate(arrays,groups,i,j,wx,wy,x,y) for x,y in corners)
            verify_quad(A,B,C,D,i,j,X,Y,stats)
    stats['families']+=1

stats=Counter()
for c in cases():verify(c,stats)
print('PASS',stats)
