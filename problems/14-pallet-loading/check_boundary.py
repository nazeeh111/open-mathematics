from itertools import product
if not __debug__: raise RuntimeError("Enable assertions")
def B(p,q):
    return 2*p*q+2-p-q-(p+q)%2

def data(p,u,m,alpha,s):
    X=2*p+1
    q=u+2*m
    Y,z=2*q+1,4*m
    t=2*(B(p,q)-(0 if alpha else z+s+(p%2)*(q%2)))
    def bit(i,j):
        if not (i and j):return 0
        if i==X:return j%2
        if j==Y:return i%2
        if i<=2 and j<=z:return 0
        v=(1+(i+j+alpha)//2)%2
        if (s%2 or (s==2 and not z)) and (i,j)==(1,z+3):v^=1
        if s>=2 and (i,j)==(3,z+1+int(not z and s==3)):v^=1
        return v
    def cell(i,j):
        w=bit(i,j)
        h=w^bit(i,j+1)
        v=w^bit(i+1,j)
        return (h^bit(i+1,j)^bit(i+1,j+1))*(-1)**(h+v)
    M=[[cell(i,j) for i in range(X)] for j in range(Y)]
    assert sum(map(sum,M))==t+1
    def labels(M):
        X,Y=len(M[0]),len(M)
        L=[[None]*X for _ in range(Y)]
        c=0
        for j,row in enumerate(M):
            for i in (range(X) if not j%2 else range(X-1,-1,-1)):
                if row[i]:
                    L[j][i]=min(c,c+row[i])
                    c+=row[i]
        for j,k,d in [(0,1,-1),(Y-1,Y-2,1)]:
            a=[i for i,v in enumerate(M[j]) if v]
            for b in range(1,len(a),2):
                i=a[b]
                L[j][i]=L[j][a[b+d]]=L[k][i]
        return L
    L=labels(M)
    K=labels(list(zip(*M)))
    for j in range(0,z,4):
        K[2][j]=K[2][j+2]=K[3][j+2]
    n=0
    for j,row in enumerate(M):
        for i,v in enumerate(row):
            if v:
                assert (i>0)<=K[i][j]<=t-(i<X-1)
                assert (j>0)<=L[j][i]<=t-(j<Y-1)
                n+=1
    return n

count=occupied=0
for p,u,m in product(range(1,7),range(1,7),range(3)):
    q=u+2*m
    if p<3 and q>p:continue
    c=(p%2)*(q%2)
    for alpha,s in product(range(2),range(4)):
        if alpha and not (c and m==s==0):continue
        if not alpha and 4*m+s+c>=B(p,q)-B(p-1,q):continue
        for i,j,k in product(range(1+(p>=5)),range(1+(u>=5)),
                             range(1+(m==2))):
            occupied+=data(p+2*i,u+2*j,m+k,alpha,s)
            count+=1
print(count,occupied)
