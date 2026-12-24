"""Second arithmetic check using tangent polygons below the call function,
direct convolutions, and bounds from a different series for logarithms.
The only floating-point use is a choice of tangent location.
"""
from math import factorial, isqrt, log
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache

if not __debug__:
    raise SystemExit('enable assertions')

P = 3*2**59
OUT = 10**12
UNIT = 2**98


def exact_lines(M, path, count, reward_units, target):
    store = [(0, 0, F(0), F(0)), (1, 0, F(1), F(0))]
    for row in Path(__file__).with_name(path).read_text().splitlines():
        j, b, a, c, d, s, h = map(int, row.split())
        assert j>0 and b>0 and min(a,c)>=0
        q, r, u, A = store[a]
        n, t, v, B = store[c]
        assert not a or (q,r)==(j-1,b)
        assert not c or (c==1 and b==1) or (n,t)==(j,b-1)
        tau = F(d,10**6)
        assert 0<=tau<=1 and u<=v
        x = F(s,10**12)
        assert (u+19*tau*v)//((1+19*tau)/10**12)==s
        charge = (A+19*(B+x+(v-x)*tau**M))/20
        assert h==-(-10**12*charge//1)
        store.append((j,b,x,F(h,10**12)))
    assert len(store)==count+2 and (j,b)==(6,M-1)
    reward = (M-1)*x-store[-1][-1]
    assert reward==F(reward_units,10**12)
    assert reward**2>F(M,20)*target**2
    print("Reconstructed exact line",reward,flush=True)


def log_series(a,b):
    # 1/2 <= a/b <= 1, return lower and upper estimates of -log(a/b).
    assert a<=b<=2*a
    low = high = 0
    x = y = UNIT
    for j in range(1,82):
        x = x*(b-a)//b
        y = (y*(b-a)+b-1)//b
        low += x//j
        high += (y+j-1)//j
    return low,high+2*y//82+1


LOG = log_series(1,2)


def tangent(k,n):
    # At z=k/n, approximate the best t for H(z) >= integral_0^t psi - z*t.
    # Concavity in t bounds the loss by the absolute derivative error.
    if k==0:
        return F(1),F(1,4),F(1,4)
    if k==n:
        return F(0),F(0),F(0)
    z = F(k,n)
    l,r = 0.,1.
    for _ in range(55):
        m = (l+r)/2
        if 1-m+m*log(m) > float(z):
            l = m
        else:
            r = m
    a,b = round(r*2**49),2**49
    t = F(a,b)
    j = 0
    while 2*a<b:
        a *= 2
        j += 1
    x,y = log_series(a,b)
    L,U = F(x+j*LOG[0],UNIT),F(y+j*LOG[1],UNIT)
    integral = t-F(3,4)*t*t
    loss = max(abs(1-t*(1+L)-z),abs(1-t*(1+U)-z))
    return t,integral-t*t*U/2,integral-t*t*L/2+loss


def polygon(n,above):
    if above:
        C = []
        for k in range(n+1):
            t,_,value = tangent(k,n)
            C.append(-(-P*(value-t*F(k,n))//1))
    else:
        # At each grid vertex impose both adjacent tangent bounds.
        # Taking a lower hull can only decrease each grid value.
        values = [P]*(n+1)
        for k in range(n):
            s = 0 if k==0 else 2*n if k==n-1 else 2*k+1
            t,b,_ = tangent(s,2*n)
            for i in [k,k+1]:
                values[i] = min(values[i],P*(b-t*F(i,n))//1)
        hull = []
        for i in range(n+1):
            while len(hull)>=2:
                l,m = hull[-2:]
                if (values[m]-values[l])*(i-m)<(values[i]-values[m])*(m-l):
                    break
                hull.pop()
            hull.append(i)
        C = [F(values[0])]
        for l,r in zip(hull,hull[1:]):
            slope = F(values[r]-values[l],r-l)
            for i in range(l+1,r+1):
                C.append(values[l]+(i-l)*slope)
        assert all(c<=v for c,v in zip(C,values))
    assert C[0]==P//4 and C[-1]==0 and len(C)==n+1
    s = [P]+[n*(x-y) for x,y in zip(C,C[1:])]+[0]
    q = [x-y for x,y in zip(s,s[1:])]
    assert min(q)>=0 and sum(q)==P and sum(i*v for i,v in enumerate(q))==n*P//4, (min(q),q[0],q[-1])
    return [int(v) for v in q]


def tables(n,deg,limit,above):
    # Ordinary coefficient multiplication, discarding unreachable upper indices.
    q = polygon(n,above)
    row = [P]
    values = []
    for j in range(deg+1):
        cumulative = moment = 0
        tmp = []
        for k,v in enumerate(row):
            cumulative += v
            moment += k*v
            tmp.append((cumulative,moment))
        values.append(tmp+[tmp[-1]]*(limit+1-len(tmp)))
        if j==deg:
            break
        ans = [0]*(min(limit,j*n+n)+1)
        for k,a in enumerate(row):
            if a:
                for l,b in enumerate(q[:len(ans)-k]):
                    ans[k+l] += a*b
        off = P-1 if above else 0
        row = [(v+off)//P for v in ans]
    return values


def estimate(z,d,n,tab,upper):
    deg = len(tab)-1
    wt = factorial(deg)*d**deg
    den = num = 0
    for i,a in enumerate(tab):
        c,m = a[(z*n)//(4*d)]
        num += wt*(c*n*z-4*d*m)
        den += wt
        if i<deg:
            wt = wt*z//((i+1)*d)
    assert z<(deg+1)*d
    tail = 1+wt*z//((deg+1)*d-z)
    if upper:
        num += n*z*P*tail
    else:
        den += tail
    return isqrt((OUT*num)**2*d//(z*(4*d*n*P*den)**2))+int(upper)


def coarse(n,d,degree,left,right):
    upper = tables(n,degree,(right*n)//(4*d),True)
    peak = max(estimate(z,d,n,upper,True) for z in range(left,right+1)
               if 5*z<=9*d+5 or 10*z>=21*d-10)
    # e^lambda sqrt(lambda) chord correction
    assert left*16>=5*d and d>=64
    corrected = F(peak)*(1+F(21,80*d*d))
    assert corrected < 143715000000
    print("Coarse exterior",n,d,degree,peak,int(corrected)+1,flush=True)


def narrow():
    n, d, degree = 1536,1024,19
    left, center, right = 1965,1981,1999
    top = tables(n,degree,850,True)
    low = tables(n,degree,850,False)
    bounds = [estimate(z,d,n,top,True) for z in range(left,right+1)]
    v = estimate(center,d,n,low,False)
    print("Independent enclosure",v,max(bounds),bounds[0],bounds[-1],flush=True)
    assert v>max(143716500000,bounds[0],bounds[-1])
    assert max(bounds)*(1+F(21,80*d*d))<143716800000

    @lru_cache(maxsize=None)
    def pair(i,z):
        def at(tab):
            c,m = tab[i][n*z//(4*d)]
            return F(c*n*z-4*d*m,4*d*n*P)
        return at(low),at(top)

    def term(i,z):
        l,r = F(z,d),F(z+2,d)
        a,b = pair(i,z)[0],pair(i,z+2)[1]
        w = 3
        x = (a-pair(i,z-w)[1])*4*d/w
        y = (pair(i,z+2+w)[1]-pair(i,z+2)[0])*4*d/w
        # Bound h''(u) using scaled densities to the left
        # of a sum. Use a second difference with a distinct stride.
        h = 34
        dens = F(0)
        if i:
            delta = pair(i,z)[1]+pair(i,z-2*h)[1]-2*pair(i,z-h)[0]
            dens = delta*F(4*d,h)**2*F(z+2,z-2*h)**(i//2)
        t = F(2*i-1,2)
        # Coefficient of H equals (1-t/lambda)^2-t/lambda^2.
        C = max((1-t/l)**2,(1-t/r)**2)-min(t/l**2,t/r**2)
        B = (max(t/l,t/r)-1)/2
        res = max(C*a,C*b)+max(B*x,B*y)+dens/16
        return max(res*l**i,res*r**i)/factorial(i)

    n0=degree+1
    tail = 10*n0**2*F(211,100)**n0/factorial(n0)/(1-F(211*(n0+1),100*n0*n0))
    best = max(sum(term(i,z) for i in range(degree+1))+tail
               for z in range(1843,2151,2))
    assert best < 0
    print("Independent second derivative test", -(-best*OUT//1))


if __name__=="__main__":
    exact_lines(32,"lines.txt",1656,181737692633,F(14367,100000))
    exact_lines(34,"lines34.txt",2243,187393384401,F(143724,1000000))
    coarse(384,192,31,60,768)
    coarse(80,80,128,320,4000)
    narrow()
