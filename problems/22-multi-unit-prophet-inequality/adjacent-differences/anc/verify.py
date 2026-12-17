"""Integer certificate for the two-choice continuous problem.

All scale parameters are powers of ten. Floating point is used to propose
points of tangency only. Its accuracy is immaterial to every inequality.
"""
from math import exp
from bisect import bisect_left
from pathlib import Path


R = 10**30
P = 10**14
L = 83714008880000
U = 83714008960000


def require(q):
    if not q:
        raise ArithmeticError("verification failed")


def ceilq(x,y):
    return -((-x)//y)


def expminus(a,b):
    # Outward bounds for exp(-a/b), in units of 1/R.
    require(a >= 0 and b > 0)
    if a >= 84*b:
        # exp(84) > (8/3)^84 > 10^30
        return 0, 1
    x = a*R//(128*b)
    v = R
    for j in range(27,0,-1):
        v = R-v*x//(R*j)
    lo, hi = v-40, v+40
    for j in range(7):
        lo, hi = lo*lo//R, ceilq(hi*hi,R)
    return lo,hi


def table(path):
    with path.open() as f:
        n = int(f.readline())
        require(n==65536)
        a,b = (list(v) for v in zip(*(map(int,f.readline().split()) for _ in range(n))))
        d,e,g,h = (list(v) for v in zip(*(map(int,f.readline().split()) for _ in range(n+1))))
        require(f.read().strip()=='')
    for x in (a,b):
        require(len(x)==n)
        require(all(0<c<=40*P for c in x))
        require(all(y>=z for y,z in zip(x,x[1:])))
    for x in (d,e):
        require(len(x)==n+1)
        require(x[0]==0 and x[-1]<P and all(y<=z for y,z in zip(x,x[1:])))
    for x in (g,h):
        require(len(x)==n+1)
        require(x[0]==P and x[-1]>0 and all(y>=z for y,z in zip(x,x[1:])))
    return n,a,b,d,e,g,h


def advance(n,a,b):
    w, v = [0]*(n+1), [0]*(n+1)
    v[-1]=R
    mass=[]
    den=P*n*n
    for i in reversed(range(n)):
        length=2*i+1
        r,s = length*a[i],length*b[i]
        require(2000*max(r,s)<=den)
        x,y=w[i+1],v[i+1]
        u,z=x,y
        cx,cy=x,y
        for h in range(1,10):
            x,y=(s*y-r*x)//(den*h),(-s*y)//(den*h)
            u,z=u+x,z+y
            cx,cy=cx+x//(h+1),cy+y//(h+1)
        w[i],v[i]=u,z
        for rate,m in ((a[i],cx),(b[i],cy)):
            lower=m*length//(n*n)-1000
            require(lower>=0)
            mass.append((rate,lower))
    return w,v,sorted(mass)


def test_policy(cells):
    # A + D z is a lower bound on coverage on [y,x], with A measured in
    # units 1/(RP), D in 1/R and y,x in 1/P.
    d=sum(w for x,w in cells)
    require(d*P>R*L and d*10**11>83714008915*R)
    print('Expected live time, lower floor at 1e-12:',d//(R//10**12),flush=True)
    a=y=0
    q=0.
    for x,w in cells:
        if d*P>=R*L:
            require(a>=0)
        else:
            q=max(q,(x+y)/(2*P),1.e-8)
            for _ in range(5):
                sq=exp(-q)
                q+=((1+q)*sq-d*P/(L*R))/max(1.e-60,q*sq)
                q=min(83.,max(1.e-14,q))
            t=min(x,max(y,round(P*q)))
            lo,hi=expminus(t,P)
            for z in (y,x):
                # B(t) + B'(t)(z-t) = 2 - [2 + 2t + t^2 - (1+t)z] exp(-t).
                c=2*P*P+2*P*t+t*t-(P+t)*z
                require((a+d*z-2*R*L)*P*P+L*c*(lo if c>=0 else hi)>=0)
        y=x
        a+=w*x
        d-=w
    require(d==0 and a>2*L*R and a*10**11>167428017798*P*R)
    print('Total selections, lower floor at 1e-12:',a//(P*R//10**12),flush=True)
    print('All coverage lines passed.',flush=True)


def envelope(d,e,g,h):
    # Min of all A+D z, with A,D in 1/P units.
    seg=[]
    for D,A in sorted(zip(d+e,g+h),key=lambda u:(-u[0],u[1])):
        if seg and seg[-1][0]==D:
            continue
        while seg:
            r,s,u,v=seg[-1]
            if (A-s)*v>u*(r-D):
                break
            seg.pop()
        if not seg:
            seg.append((D,A,0,1))
        else:
            seg.append((D,A,A-s,r-D))
    require(seg[-1][0]==0)
    p=R*seg[0][1]
    for k in range(1,len(seg)):
        r,s,u,v=seg[k]
        drop=seg[k-1][0]-r
        require(v==drop and drop>0 and u>0)
        lo,hi=expminus(u,v)
        p+=2*R*v-(2*v+u)*hi
    print('Lines retained:',len(seg),'prophet lower floor at 1e-12:',p//(P*R//10**12),flush=True)
    require(len(seg)==92323 and p*10**11>59766224943*P*R)
    return seg,p


def gaps(n,d,e,g,h):
    # Replace the derivative on each interval by the linearly
    # interpolated intercept. Supremum error uses total variation.
    total=0
    for pos,A,var in ((d,g,2),([x+y for x,y in zip(d,e)],h,1)):
        cum,peak=0,0
        for i in range(n):
            cum+=2*n*n*(pos[i+1]-pos[i])-(2*i+1)*(A[i]+A[i+1])
            peak=max(peak,abs(cum))
        inc=(var+1)*peak
        mx=max((2*i+1)*(A[i]-A[i+1]) for i in range(n))
        print("Weighted derivative errors, ceilings at 1e-12:",ceilq(inc*10**12,2*n*n*P),ceilq(var*mx*10**12,8*n*n*P))
        total+=4*inc+var*mx
    return ceilq(total*R,8*n*n*P)


def start(path):
    n,a,b,d,e,g,h=table(path)
    w,v,mass=advance(n,a,b)
    test_policy(mass)
    seg,j=envelope(d,e,g,h)
    gap=gaps(n,d,e,g,h)
    defect=gap+ceilq((d[-1]+e[-1])*R,P)-L*j//(P*P)
    print('Integrated error bound, ceiling at 1e-12:',ceilq(defect,R//10**12),flush=True)
    print('Computed upper bound ceiling at 1e-12:',ceilq((P*gap+(d[-1]+e[-1])*R)*10**12,j),flush=True)
    require(P*(d[-1]+e[-1])*R+gap*P*P < U*j)
    require(0<defect<R//(2*10**9))
    return n,a,b,d,e,g,h,w,v


def error(A,D,z,q,A0,D0):
    # Interpolation provides an upper line for H with slope at most D0-q.
    x=D0-q
    if x>D[-1]:
        y=A[-1]-A0
    else:
        k=bisect_left(D,x)
        if not k or D[k]==x:
            y=A[k]-A0
        else:
            y=A[k]-A0+ceilq((A[k-1]-A[k])*(D[k]-x),D[k]-D[k-1])
    return y*P-z*q


def penalty(A,D,z,q,A0,D0):
    return max(0,error(A,D,z,q,A0,D0),error(A,D,z,-q,A0,D0))


def offset(n,A,D,r,tau):
    start=bisect_left(D,tau)
    require(start>0)
    p=0
    for i in range(start,n):
        left = penalty(A,D,r[i],tau,A[i],D[i])
        end = penalty(A,D,r[i],tau,A[i+1],D[i+1])
        p+= (left+end)*(2*i+1)
    return start,ceilq(p*R,2*P*P*n*n)


def integrated(x):
    p=[0]
    for i in range(len(x)-1):
        p.append(p[-1]+(2*i+1)*(x[i]+x[i+1]))
    return p


def side(n,a,A,D,j):
    U,V=integrated(A),integrated(D)
    sizes=[2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1024,1536,2048,3072]
    lower,upper = {},{}
    scores=[]
    for i in range(6400,62400,64):
        # t_i is the node, a_i the proposed rate in the next cell
        if i*i*20<n*n:
            eps=(250,900)[j]
        elif i*i*25<4*n*n:
            eps=(110,300)[j]
        elif i*i*2<n*n:
            eps=(52,125)[j]
        else:
            eps=(32,100)[j]
        for sign in (-1,1):
            z=a[i]+sign*(P//1000)*eps
            best=0
            for step in sizes:
                r=i-2*step*sign
                l,u=sorted([i,i-sign*step])
                if r<0 or r>n or l*l*200<n*n or u*u*100>92*n*n:continue
                size=2*(u*u-l*l)
                score=(U[u]-U[l]-size*A[r])*P+z*(V[u]-V[l]-size*D[r])
                if j==0:
                    w=230 if u*u*5<=4*n*n else 85
                else:
                    w=25 if l*l*10<n*n else 55 if l*l*5<n*n else 100
                best=max(best,w*score)
            require(best*10**9>2*1000*n*n*P*P)
            scores.append(best)
            (upper if sign==1 else lower)[i]=z
    print('Row',j+1,len(scores),'one-sided monotonicity checks passed.')
    print('Minimum gain in 1e-12',min(scores)*10**12//(2*1000*n*n*P*P),flush=True)
    require(min(scores)*10**11 > (698 if j==0 else 493)*2*1000*n*n*P*P)
    return lower,upper



def prove(n,a,b,d,e,g,h,w,v):
    R1,R2=10**9,3*10**8
    s,x=offset(n,g,d,a,R1)
    t,y=offset(n,h,e,b,R2)
    require(s*s*10**6<=11*n*n and t*t*10000<=8*n*n)
    err1=ceilq((x+R//10**9)*P*10**6,R1*R)
    err2=ceilq((y+R//10**9)*P*10**6,R2*R)
    print("Weighted rate errors, ceilings at 1e-6:",err1,err2,flush=True)
    require(err1<=300 and err2<=800 and t>=s)
    ds=t1=t2=0
    qlo=qhi=0
    minp=minm=10*P*P
    ell,elhi=side(n,a,g,d,0)
    emu,muhi=side(n,b,h,e,1)
    N=n*n

    def meets(l,u):
        return left*1000<=u*N and right*1000>=l*N

    for i in range(n):
        left=i*i
        right=(i+1)*(i+1)
        length=right-left
        require((a[i]+b[i])*length*2000<=N*P)
        # The scaled ratios (h-g)/h have extrema at the endpoints.
        lo=min((h[k]-g[k])*P//h[k] for k in (i,i+1))
        hi=max(ceilq((h[k]-g[k])*P,h[k]) for k in (i,i+1))
        require(lo>=0)
        for k in (i,i+1):
            require((h[k]-g[k])*N<=20*k*k*h[k])
        # The ratio bound inside also follows by concavity of t*h(t).
        num=(g[i]-g[i+1])*P
        den=(h[i]-h[i+1])*P
        low=(num//g[i]-ceilq(den,h[i+1]))*N+length*(b[i]*lo//P-a[i])
        high=(ceilq(num,g[i+1])-den//h[i])*N+length*(ceilq(b[i]*hi,P)-a[i])
        ds+=max(-low,high,0)
        t1+=max(length*a[i]-N*(num//g[i]),N*ceilq(num,g[i+1])-length*a[i])
        t2+=max(length*ceilq(b[i]*hi,P)-N*(den//h[i]),N*ceilq(den,h[i+1])-length*(b[i]*lo//P))

        # Occupancies and time limits for the offset estimates.
        wi=w[i]-2*R//1000
        vi=v[i]-2*R//1000
        if i>=t:
            require(vi*P*6>hi*R)
            if left*10<=9*N:
                require(wi*100>11*R)
            if meets(0,1):
                require(wi*4>R and vi*1000>26*R)
        if left*200>=N and right*100<=92*N:
            require(wi*1000>=(230 if right*5<=4*N else 85)*R)
            require(vi*1000>=(25 if left*10<N else 55 if left*5<N else 100)*R)
        if meets(240,315):
            require(wi*100>58*R and (vi+4*R//1000)*5<R)
        if meets(600,600):
            require(vi*100>47*R)
        if i>=t and meets(0,115):
            require((wi+4*R//1000)*100<47*R)
        if meets(1,1):
            require((wi+4*R//1000)*100<29*R)
        rlo=lo-12*P//1000
        rhi=hi+12*P//1000
        if meets(240,315):
            require(rlo*100>=41*P and rhi*100<=46*P)
        if meets(600,900):
            require(rhi*10<4*P)
        if meets(900,1000):
            require(100*a[i]<17*P and 100*h[i]<34*P)
        if meets(900,900):
            require(100*rlo>27*P and 100*rhi<32*P)
        if meets(10,900):
            z=64*(i//64)
            xlo,xhi=ell[z+64],elhi[z]
            ylo,yhi=emu[z+64],muhi[z]
            if meets(10,10):
                require(xlo>6*P)
            if meets(240,240):
                require(yhi*100<485*P)
            if meets(440,440):
                require(xlo*5>4*P)
            if meets(900,900):
                require(xhi*100<17*P and yhi*100<158*P)
            if meets(10,240):
                minp=min(minp,P*xlo-rhi*yhi)
            if meets(315,900):
                minm=min(minm,rlo*ylo-P*xhi)
        # Partial integrals up to the left and right boundary.
        if meets(315,315):
            require((qhi+length*rhi)*1000<115*N*P)
        if meets(600,600):
            require((qhi+length*rhi)*100<24*N*P)
        if meets(900,900):
            require(qlo*1000>307*N*P and (qhi+length*rhi)*1000<332*N*P)
        qlo+=length*max(0,rlo)
        qhi+=length*rhi

    print('Equation error ceiling at 1e-6:',ceilq(ds*10**6,P*N))
    print('Separate logarithmic derivative errors at 1e-6:',ceilq(t1*10**6,P*N),ceilq(t2*10**6,P*N))
    require(max(ds,t1,t2)*10**4<P*N)
    ar=integrated(h)[-1]
    require(50032*2*P*N<ar*10**5<50034*2*P*N)
    print('Two sign margins, floors at 1e-6:',minp*10**6//(P*P),minm*10**6//(P*P))
    require(100*minp>21*P*P and 100*minm>12*P*P)
    print('All checks passed.')


if __name__ == "__main__":
    prove(*start(Path(__file__).with_name("trial.txt")))
