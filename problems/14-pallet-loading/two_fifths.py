"""The sharp two-fifths bound and its nonexpanding physical reader.

Construct an attaining input with Layout(g, R), g = 15*k+3, R >= 1.
The certificate is the pair (g,R) in binary.  The independent upper test
returns UNKNOWN outside its domain or when the inequality is inconclusive.
No method in this file iterates to a pallet length, group count or tile count.
"""
from fractions import Fraction
from math import comb, gcd


def _require(condition):
    if not condition:
        raise ValueError("Outside the stated construction")


def _positive(*v):
    return all(type(x) is int and x > 0 for x in v)


def _first(n, pred):
    """First true index in [0,n), with n as the sentinel."""
    a,b=0,n
    while a<b:
        m=(a+b)//2
        if pred(m):
            b=m
        else:
            a=m+1
    return a


def _sum(start, stop, poly, degree=3):
    """Sum a polynomial over an integer interval by forward differences."""
    n=stop-start
    if n<=0:
        return 0
    v=[poly(start+i) for i in range(min(n,degree+1))]
    ans=0
    for k in range(len(v)):
        ans+=v[0]*comb(n,k+1)
        v=[b-a for a,b in zip(v,v[1:])]
    return ans


def _clip(value, size):
    return min(size,max(0,value))


class _Axis:
    def __init__(self, z, g, R, w, K, r0, step):
        self.z=z
        self.g=g
        self.R=R
        self.w=w
        self.K=K
        self.r0=r0
        self.step=step
        self.short=z
        self.long=(3*z+1)//2
        self.modulus=self.long+z
        self.center=z+self.suffix(R-1)
        self.size=2*self.center+K*z
        self.pulse=w*self.modulus

    def r(self,i):
        return self.r0+i*self.step

    def rsum(self,n):
        return n*self.r0+self.step*(n*(n-1)//2)

    def suffix(self,i):
        return (i+1)*((3*self.z+self.w)//2)-self.g*self.rsum(i+1)

    def base(self,i):
        return self.z+self.suffix(i)

    def alpha(self,i):
        return 2*self.z+self.r(i)

    def side(self,is_a):
        return self.z if is_a else self.long

    def endpoint(self,i,j,is_a,end):
        """Chain projection along the second axis, using (A)."""
        start=self.base(i-int(is_a and j==0))+j*self.alpha(i)
        if not end:
            return start
        return start+((3*self.r(i)-2)*self.z if is_a else self.r(i)*(3*self.z+1))

    def strip(self,i):
        return self.size-self.endpoint(i,self.g-1,False,True)

    def fixed_j(self,y,lo,is_a,end,j):
        """Count and sum endpoints <= y for i in [lo,R) at fixed j."""
        E=lambda i:self.endpoint(i,j,is_a,end)
        hi=_first(self.R,lambda i:E(i)>y)
        return max(0,hi-lo),_sum(lo,hi,E,2)

    def moments(self,y,lo,is_a,end):
        """Count and sum all endpoints <= y at i in [lo,R), 0<=j<g."""
        if lo>=self.R:
            return 0,0
        count,total=self.fixed_j(y,lo,is_a,end,0)
        # For j>=1, the nominal doubled coordinate is b+a*i+4*j.
        # The exact endpoint differs by less than z/8 before doubling.
        a=3+(6*self.step if end else 0)
        b=5+(6*self.r0-4*int(is_a) if end else 0)
        m=2*y//self.z
        for residue in range(4):
            first=lo+residue
            if first>=self.R:
                break
            length=(self.R-first+3)//4
            c=b+a*first
            # q0-a*n is the last j definitely included, before clipping.
            q0=(m-1-c)//4
            z0=_clip((q0-(self.g-1))//a+1,length)
            z1=_clip((q0-1)//a+1,length)
            for s,t,full in ((0,z0,True),(z0,z1,False)):
                if s>=t:
                    continue
                def width(k):
                    return self.g-1 if full else q0-a*k
                def block(k):
                    i=first+4*k
                    h=width(k)
                    return h*self.endpoint(i,1,is_a,end)+h*(h-1)//2*self.alpha(i)
                count+=_sum(s,t,width,1)
                total+=_sum(s,t,block,3)
            # At a fixed boundary ordinate the residual decreases strictly.
            for q in (m,m+1):
                if (q-c)%4:
                    continue
                head=(q-c)//4
                low=_clip((head-self.g)//a+1,length)
                high=_clip((head-1)//a+1,length)
                if low>=high:
                    continue
                E=lambda k:self.endpoint(first+4*k,head-a*k,is_a,end)
                low+=_first(high-low,lambda k:E(low+k)<=y)
                count+=high-low
                total+=_sum(low,high,E,2)
        return count,total

    def partial_group(self,y,i,j0,is_a,end):
        """Number of endpoints <= y for j in [j0,g)."""
        n=int(j0==0 and self.endpoint(i,0,is_a,end)<=y)
        j=1+(y-self.endpoint(i,1,is_a,end))//self.alpha(i)
        return n+max(0,min(self.g-1,j)-max(j0,1)+1)

    def width_before(self,x):
        """Length and number of full boxes in the first x columns of AC words."""
        i=_first(self.R,lambda j:self.strip(j)<=x)
        if i==self.R:
            return 0,0
        span=(self.R-1-i)*self.pulse+min(self.pulse,x-self.strip(i))
        m,t=divmod(span,self.modulus)
        return span,2*m+int(t>=self.z)

    def in_strip(self,y):
        i=_first(self.R,lambda k:self.endpoint(k,self.g-1,False,True)>y)
        return i<self.R and self.endpoint(i,0,True,True)<=y

    def diagonal(self,y):
        if y<self.z:
            return 0
        if self.center<=y<self.size-self.center:
            return 1+(y-self.center)//self.z
        if y>=self.size-self.z:
            return self.K+1
        return -1

    def central_start(self,n):
        if n==0:
            return 0
        if n==self.K+1:
            return self.size-self.z
        return self.center+(n-1)*self.z


def _side_area(x,y,stop):
    """Area of signed boxes below stop in the lower-right part."""
    def positive(values):
        n,total=values
        return stop*n-total
    ans=0
    for is_a in (False,True):
        ans+=x.side(is_a)*(positive(y.moments(stop,0,is_a,False))
                            -positive(y.moments(stop,0,is_a,True)))
    ans+=x.R*x.pulse*_clip(stop-y.z,y.z)
    ans+=x.z*(positive(y.fixed_j(stop,0,True,True,0))
              -positive(y.fixed_j(stop,0,False,True,y.g-1)))
    return ans


def _all_area(x,y,stop,total):
    central=(_clip(stop,y.z)+_clip(stop-y.center,y.K*y.z)
             +_clip(stop-(y.size-y.z),y.z))
    return (x.z*central+_side_area(x,y,stop)
            +total-_side_area(x,y,y.size-stop))


def _slot(z,n):
    group,rem=divmod(n,2*z.g)
    return z.R-1-group,z.g-1-rem//2,rem%2==1


def _offset(z,n):
    group,rem=divmod(n,2*z.g)
    a=4+(4*z.g+6)*group+4*(rem//2)
    return a+((5 if rem//2==z.g-1 else 2) if rem%2 else 0)


def _complete_slots(x,y,row,n):
    """Sum widths and counts of the active chains among the first n."""
    group,rem=divmod(n,2*y.g)
    lo=y.R-group
    width=count=0
    for is_a in (False,True):
        active=y.moments(row,lo,is_a,False)[0]-y.moments(row,lo,is_a,True)[0]
        if rem:
            j0=y.g-(rem+int(not is_a))//2
            active+=y.partial_group(row,lo-1,j0,is_a,False)
            active-=y.partial_group(row,lo-1,j0,is_a,True)
        width+=active*x.side(is_a)
        count+=active
    return width,count


def _side_line(x,y,col,row):
    """Occupied width in [0,col) and the number of completed boxes."""
    p=(col*y.z-row*x.z)//(x.z*y.z)
    n=2*y.g*y.R
    lo=_first(n,lambda s:_offset(y,s)>p-2)
    hi=_first(n,lambda s:_offset(y,s)>p+2)
    width,count=_complete_slots(x,y,row,lo)
    for s in range(lo,hi):
        i,j,is_a=_slot(y,s)
        t=y.endpoint(i,j,is_a,False)
        if not t<=row<y.endpoint(i,j,is_a,True):
            continue
        rank=(row-t)//y.side(is_a)
        left=x.size-x.endpoint(i,j,is_a,True)+rank*x.side(is_a)
        width+=_clip(col-left,x.side(is_a))
        count+=int(col>=left+x.side(is_a))
    if y.z<=row<2*y.z:
        w,k=x.width_before(col)
        width+=w
        count+=k
    if y.in_strip(row):
        width+=_clip(col-x.size+2*x.z,x.z)
        count+=int(col>=x.size-x.z)
    return width,count


def _line(x,y,col,row):
    """Occupied width. The returned bit is read only at a free unit cell."""
    other=y.size-1-row
    w0,c0=_side_line(x,y,col,row)
    w1,c1=_side_line(x,y,x.size,other)
    w2,c2=_side_line(x,y,x.size-col,other)
    n=y.diagonal(row)
    width=w0+w1-w2
    count=c0+c1-c2
    if n>=0:
        left=x.central_start(n)
        width+=_clip(col-left,x.z)
        count+=int(col>=left+x.z)
    return width,count%2


class Layout:
    """A constructive positive instance. All indices are zero based."""
    def __init__(self,g,R):
        _require(_positive(g,R) and g%15==3)
        self.g,self.R=g,R
        self.w=w=(4*g+3)//5
        step=4*g//3+1
        r0=4*(g+R)
        self.K=K=3*(r0+(R-1)*step)+4*g
        self.S=S=R*r0+step*(R*(R-1)//2)
        self.t=t=K+1+2*g*(5*S-2*R)
        self.ell=ell=10*t+1
        self.h=h=ell+2
        self._x=X=_Axis(ell,g,R,w,K,r0,step)
        self._y=Y=_Axis(h,g,R,w,K,r0,step)
        self.a,self.b=a,b=Y.modulus,X.modulus
        self.W,self.H=W,H=a*X.size+1,b*Y.size-1
        self.N,rest=divmod(W*H,a*b)
        self.m=t*h//a
        self.p=self.q=self.m+2*w*R-4*g*S
        _require(rest==t and t<min(a,b)-1 and b*h-a*ell==1 and self.p>0)
        self._A=ell*h
        self._D=X.long*Y.long
        self._B=h*X.long
        self._C=ell*Y.long
        self._central=(K+2)*self._A
        self._side=self._groups(R)
        self._occupied=_side_area(X,Y,Y.size)
        self._signed=self._central+2*self._side
        _require(self._signed+self._free(Y.size)==self.N)

    @property
    def instance(self):
        return self.W,self.H,self.a,self.b,self.N

    def _groups(self,n):
        s=self._x.rsum(n)
        return (self.g*(2*s*self._D+(3*s-2*n)*self._A)
                +n*self.w*(2*self._A+self._B+self._C))

    def _free(self,stop):
        return self._x.size*stop-_all_area(self._x,self._y,stop,self._occupied)

    def _box(self,index):
        x,y=self._x,self._y
        if index<self._central:
            n,i=divmod(index,self._A)
            return x.central_start(n),y.central_start(n),1,1,i
        flip,i=divmod(index-self._central,self._side)
        group=_first(self.R,lambda k:self._groups(k+1)>i)
        i-=self._groups(group)
        r=x.r(group)
        length=2*r*self._D+(3*r-2)*self._A
        if i<length*self.g:
            j,i=divmod(i,length)
            is_a=i>=2*r*self._D
            if is_a:
                n,i=divmod(i-2*r*self._D,self._A)
            else:
                n,i=divmod(i,self._D)
            X=x.size-x.endpoint(group,j,is_a,True)+n*x.side(is_a)
            Y=y.endpoint(group,j,is_a,False)+n*y.side(is_a)
            sx=sy=1 if is_a else -1
        else:
            i-=self.g*length
            if i<self.w*(self._A+self._C):
                n,i=divmod(i,self._A+self._C)
                X=x.strip(group)+n*x.modulus
                Y=y.z
                sx=sy=1
                if i>=self._A:
                    i-=self._A
                    X+=x.z
                    sx=-1
            else:
                i-=self.w*(self._A+self._C)
                n,i=divmod(i,self._A+self._B)
                X=x.size-2*x.z
                Y=y.size-y.strip(group)-n*y.modulus-y.z
                sx=sy=1
                if i>=self._A:
                    i-=self._A
                    Y-=y.long
                    sy=-1
        if flip:
            X=x.size-X-x.side(sx>0)
            Y=y.size-Y-y.side(sy>0)
        return X,Y,sx,sy,i

    def tile(self,index):
        """Return (left,bottom,width,height) for one physical tile."""
        if type(index) is not int or not 0<=index<self.N:
            raise IndexError(index)
        a,b=self.a,self.b
        if index<self._signed:
            x,y,s,t,j=self._box(index)
            row,col=divmod(j,self.h if s==1 else self._y.long)
            return a*x+int(s<0)+col*b,b*y-int(t<0)+row*a,b,a
        q=index-self._signed
        X,Y=self._x,self._y
        y=_first(Y.size,lambda r:self._free(r+1)>q)
        q-=self._free(y)
        x=_first(X.size,lambda u:u+1-_line(X,Y,u+1,y)[0]>q)
        f=_line(X,Y,x,y)[1]
        g=_line(Y,X,y,x)[1]
        return a*x+f,b*y-g,a,b


def verify(W,H,a,b,n,certificate):
    """The certificate is the pair (g,R) in binary, in the displayed order."""
    if not _positive(W,H,a,b,n):
        return False
    if type(certificate) not in (tuple,list) or len(certificate)!=2:
        return False
    g,R=certificate
    if not _positive(g,R) or max(g,R)>min(a,b) or g%15!=3:
        return False
    z=Layout(g,R)
    return (W,H,a,b)==z.instance[:4] and n<=z.N

def inspect(W,H,a,b):
    if not all(type(v) is int and v>0 for v in (W,H,a,b)):
        raise ValueError("Positive integral dimensions required")
    g=gcd(a,b)
    W,H,a,b=W//g,H//g,a//g,b//g
    P=a*b
    N,t=divmod(W*H,P)
    rec=dict(W=W,H=H,a=a,b=b,g=g,N=N,t=t,excluded=False)
    if not 1<=t<=min(a,b)-2 or W%a not in (1,a-1) or H%b not in (1,b-1):
        return rec
    inv=pow(b,-1,a)
    def periods(z):
        return (z-b*(z*inv%a))//P
    p,q=periods(W),periods(H)
    if min(p,q)<0:return rec
    eta=1 if W%a==1 else -1
    theta=1 if H%b==b-1 else -1
    s=1 if 2*inv<a else -1
    h=s*inv%a
    l=(b*h-s)//a
    e,f=s*eta,s*theta
    delta=int(e<0)+int(f<0)
    u,v=Fraction(b-l,l),Fraction(a-h,h)
    W0,H0=Fraction(W-eta,a*l),Fraction(H+theta,b*h)
    m=t*h//a
    D=max(0,m-e*(q+delta),m-f*(p+delta))
    B,C=D-m+e*(q+delta),D-m+f*(p+delta)
    M=B+C
    rec.update(p=p,q=q,h=h,l=l,e=e,f=f,m=m,D=D,B=B,C=C,u=u,v=v,W0=W0,H0=H0)
    if not D:return rec
    X=W0-u-2*(e==1)
    Y=H0-v-2*(f==1)
    if min(X,Y)<0:
        rec.update(excluded=True,reason="forced box fails the signed wall margins")
        return rec
    bx,by=min(Fraction(1,2),u-1),min(Fraction(1,2),v-1)
    eps=u/bx+v/by-6
    if eps>Fraction(3,116):return rec
    demand=48*D-21*M-58*eps*(t+e*f+2*M)
    cap=2*(W0/bx)*(H0/by)+(7-4*e)*(H0/by)+(7-4*f)*(W0/bx)
    rec.update(bx=bx,by=by,eps=eps,demand=demand,capacity=cap,excluded=demand>cap,
               reason="directed gap obstruction")
    return rec


def decide(W,H,a,b,n):
    if type(n) is not int or n<1:raise ValueError("Positive integral target required")
    rec=inspect(W,H,a,b)
    if n>rec["N"] or n==rec["N"] and rec["excluded"]:return "NO"
    if n<rec["N"] and min(rec.get("p",0),rec.get("q",0))>=1:return "YES"
    return "UNKNOWN"
