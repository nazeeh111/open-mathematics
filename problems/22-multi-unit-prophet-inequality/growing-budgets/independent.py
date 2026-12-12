"""Independent exact check, Python standard library, run normally from any folder."""
import hashlib, json
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit('assertions required')
data = Path(__file__).with_name("upper.json").read_bytes()
assert hashlib.sha256(data).hexdigest() == 'a3eefc6b181363b09da0c5451a302830ed90a3f7ee5ec2d70a022e6f0a4a0be7'
tab = json.loads(data)
assert [tab[k] for k in ('T','step','units')] == [96,64,10000]
B=96
M=2048
S=10**21                   # mass denominator
K=10**60                   # fixed point scale
U=320000                   # control denominator, linear lattice interpolation
L=8192
R=220
assert len(tab['actions'])==B
# pi/4 = arctan(1/2)+arctan(1/3), via tangent addition on (0,pi/2).
def angle(q):
    return sum(F((-1)**n,(2*n+1)*q**(2*n+1)) for n in range(120))
pil=4*(angle(2)+angle(3))
pih=pil+4*sum(F(1,241*q**241) for q in [2,3])
p=pil*K//1
assert pih*K<p+2

# Write t=a/b. S1=sum (2t)^j/(2j+1)!!, S2=exp(t).
# A=sqrt(t/pi)*S1/S2 by expanding exp(t*(1-u*u)) for 0<=u<=1.
# Each floor loses <1 unit, and all descendants of any loss sum to <= exp(t).
# Each series tail after j=220 is bounded by twice the next exp term.
assert 2*41**(R+1)*K < factorial(R+1)
err=R*3**41+1
def estimate(a,b):
    assert 0<=a<=41*b
    x=y=s1=s2=K
    for j in range(1,R+1):
        x=x*(2*a)//((2*j+1)*b)
        y=y*a//(j*b)
        s1+=x
        s2+=y
    lo=isqrt(K**3*a//((p+2)*b))
    hi=1+isqrt(K**3*a//(p*b))
    lower=S*lo*s1//(K*(s2+err))
    upper=S*hi*(s1+err)//(K*s2)
    assert lower==upper, (a,b,lower,upper)
    return lower, s2+err

def noise(i):
    var=F((i+1)**3-i**3,3*B**3)
    # t=(k+1/2)^2/(2*M^2*var)
    half=[]
    k=0
    while True:
        t=F((2*k+1)**2,8*M*M)/var
        if t>41: break
        curr=estimate(t.numerator,t.denominator)[0]
        half.append(max(0,curr-(-curr if not k else prev)-4))
        prev=curr
        k+=1
    return list(reversed(half[1:]))+half

# Translate exact base-2^144 polynomial product back to centered coordinates.
width=18
assert 1<<(8*width)>S*S
def encode(vals):
    assert min(vals)>=0 and sum(vals)<=S
    return int.from_bytes(b''.join(n.to_bytes(width,'little') for n in vals),'little')
def convolve(a,b):
    prod=encode(a)*encode(b)
    buf=prod.to_bytes(width*(len(a)+len(b)-1),'little')
    start=width*(len(b)//2)
    return [int.from_bytes(buf[j:j+width],'little')//S for j in range(start,start+width*len(a),width)]
def direct(a,b):
    mid=len(b)//2
    return [sum(x*b[i+mid-j] for j,x in enumerate(a) if 0<=i+mid-j<len(b))//S for i in range(len(a))]
for aa,bb in [([0,S,0],[S//2,0,S//2]),([S-1,0,1],[S-2,1,1]),([S],[0,S,0])]:
    assert convolve(aa,bb)==direct(aa,bb)
# Propagate only nonnegative state indices explicitly when computing drift.
# Mirror each positive source in the signed drift measure.
w=[0]*L+[S]+[0]*L
# For signed call excess, group positive-action masses by the largest active strike.
ncall=[0]*401
zcall=[0]*401
num=0
for i,row in enumerate(tab['actions']):
    assert len(row)==257 and row[0]==0
    assert all(type(n)==int and 0<=n<=40000 for n in row)
    d=[0]*len(w)
    assert w==w[::-1]
    for j in range(L+1):
        mass=w[j+L]
        if mass==0: continue
        left=j//32
        z=32*row[left]+(j%32)*(row[min(256,left+1)]-row[left])
        assert 0<=z<=4*U
        if z:
            q=(z-1)//3200
            ncall[q]+=mass
            zcall[q]+=z*mass
        # M/(2*B*U)=1/30000
        assert M*30000==2*B*U
        whole,part=divmod(z,30000)
        for pos,f in [(j-whole,30000-part),(j-whole-1,part)]:
            if f==0:continue
            assert abs(pos)<=L
            m=mass*f//30000
            d[L+pos]+=m
            if j:d[L-pos]+=m
    assert d==d[::-1] and sum(d)<=sum(w)
    kernel=noise(i)
    num+=(len(kernel)+1)//2
    wn=convolve(d,kernel)
    assert wn==wn[::-1] and sum(wn)<=sum(d)
    w=wn
    if i%16==15:print('step',i+1,'mass loss',S-sum(w),flush=True)
loss=S-sum(w)
moment=F(sum(j*w[j+L] for j in range(1,L+1)),S*M)
print('verified kernel boundaries',num,'loss',loss,'/',S,'half moment',moment,float(moment))
assert loss*10**10<S and moment<F(1483,10000)
m=n=0
peak=F(-1)
for h in reversed(range(401)):
    m+=zcall[h]
    n+=ncall[h]
    strike=F(h,100)
    lower,ehi=estimate(h*h,20000)
    phi0=isqrt(K**3//(2*(p+2)))
    normal=F(phi0,ehi)-strike*(F(1,2)-F(lower,S))
    call=F(m-3200*h*n,U*B*S)+F(2*loss,S)
    if call-normal>peak:peak,where=call-normal,h
print('peak upper',peak,float(peak),'at',where,'/100')
assert peak<F(1,10000)
# Round up all error charges with explicitly checked rational bounds.
def upperroot(f,scale=10**15):
    return F(1+isqrt(f.numerator*scale**2//f.denominator),scale)
rounding=upperroot(F(B,8*M*M))
assert 2*rounding+2+upperroot(F(1,3)) < 3
missing=F(3,2)*upperroot(F(loss,S))
cert=moment+rounding+missing+(peak+F(1,200000))/2
print('rounding',float(rounding),'missing',float(missing),'combined upper',float(cert))
assert cert<F(1501,10000)
