"""Access labels by tensor interpolation on a bounded set of signed arrays."""
from itertools import product
from collections import Counter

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
    B=[[(H[j][i]^H[j][i+1])*(-1)**(H[j][i]+V[j][i]) for i in range(X)] for j in range(Y)]
    assert sum(map(sum,B))==t+1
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
                assert len(signs)<=1 and all(abs(v)==1 for v,d in signs),(i,j,signs)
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


def reduce_count(p):
    # Preserve parity. Return the base count and number of additional copies.
    n=max(0,(p-5)//2)
    return p-2*n,n


def weights(pos,start,n):
    # Tuples are (weight, sample-expansion bit, coordinate correction).
    if n==0 or pos<start:
        return [(1-n,0,0),(n,1,0)] if n else [(1,0,0)]
    u=(pos-start)//4
    if u>n:
        return [(1-n,0,-4*n),(n,1,4-4*n)]
    return [(1-n,0,-4*u),(n-u,1,-4*u),(u,1,4-4*u)]


class Template:
    """Take p>=q in the selected core, prior to optional transposition."""
    def __init__(self,p,q,e,r,flip=False):
        self.flip=flip
        self.unit=(r==0)
        if self.unit:
            assert e==1 and p==q==0
            return
        d=bound(p,q,e)-r
        assert p>=q>=1 and 0<=d<bound(p,q,e)-bound(p-1,q,e)
        f=d-int(not e and p%2 and q%2)
        m,s=divmod(max(0,f),4)
        self.z=4*m
        p,self.nx=reduce_count(p)
        u,self.ny=reduce_count(q-2*m)
        self.nz=max(0,m-2)
        self.data=samples(p,u,m-self.nz,e,int(f<0),s)

    def signed_label(self,i,j,transpose=False):
        """L(i,j), or K(j,i) if transpose is True. For occupied cells only."""
        if self.unit:
            return i
        if transpose!=self.flip:
            i,j=j,i
            index=5
        else:
            index=6
        total=0
        for (a,h,x),(b,k,y),(c,l,z) in product(
                weights(i,5,self.nx),
                weights(j,self.z+5,self.ny),
                weights(j,4,self.nz)):
            if a*b*c:
                value=self.data[h+2*k+4*l][i+x,j+y+z]
                assert value[0]
                total+=a*b*c*value[index]
        return total
