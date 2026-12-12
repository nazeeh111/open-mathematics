"""Integer and rational replay. Floating point only suggests checked lines."""
import json
import math
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")
data = json.loads(Path(__file__).with_name("witness.json").read_text())
H, policy = data["H"], data["policy"]
assert max(H)<=3*10**9 and max(b-a for a,b in zip(H,H[1:]))<=10**9//40
assert len(H) == 640 and len(policy) == 100
assert all(type(v) is int and v > 0 for v in H)
assert all(type(p) is type(q) is int and 0 < p < q <= 12*10**7 for p,q in policy)

def ceil(x):
    return -(-x.numerator // x.denominator)

def expneg(x):
    """Lower bound for exp(-x), error < 10^-24 by Bernoulli and squaring."""
    assert 0 <= x <= 20
    D = 10**65
    v = D - ceil(x * D / 2**96)
    for _ in range(96):
        v = v*v//D
    return F(v,D)

def log_up(x):
    j = math.ceil(10**7 * math.log(float(x))) + 1
    y = F(j,10**7)
    if j >= 0:
        assert (expneg(y)+F(1,10**24))*x <= 1
    else:
        assert x <= expneg(-y)
    return y

def flow():
    a,b = F(1),F(0)
    terms, centers = [],[]
    D = 10**25
    for P,Q in reversed(policy):
        p,q = F(P,10**7),F(Q,10**7)
        # Alternating Taylor polynomials, with negative arguments in [-.12,0].
        def exp_series(x,k):
            v = F(1)
            for i in range(k,0,-1):
                v = 1-x*v/i
            return v
        el,eu = exp_series(p/100,19),exp_series(p/100,20)
        fl,fu = exp_series(q/100,19),exp_series(q/100,20)
        a1,b1 = a*fl,b*el+a*q*(el-fu)/(q-p)
        w2 = a*(1-fu)/q
        w1 = (b*(1-eu)+q*w2-a*q*(eu-fl)/(q-p))/p
        assert min(w1,w2,a1,b1) >= 0
        terms.extend([(P,int(D*w1)),(Q,int(D*w2))])
        centers.append((float((a+a1)/2),float((a+b+a1+b1)/2)))
        a,b = F(int(D*a1),D),F(int(D*b1),D)
    terms.sort()
    slope,intercept = sum(w for _,w in terms),0
    i = 0
    # Width 1/1000. A is concave, |B''|<=1. First cell by A(x)>=x A(.001)/.001.
    for j in range(1,12001):
        while i<len(terms) and terms[i][0] <= j*10000:
            q,w = terms[i]
            intercept += q*w
            slope -= w
            i += 1
        x = F(j,1000)
        cov = F(intercept+j*10000*slope,D*10**7)
        assert cov >= F(837,1000)*(2-(2+x)*expneg(x))+min(x+F(1,1000),1)*F(1,8*10**6),j
        if j==1: assert cov >= F(837,1000)*x
    assert slope == 0 and cov >= F(1674,1000)
    return centers[::-1]

def line(j,a,w):
    # A + C*u >= exp(f_b(u)) by tangency, or by the chord of exp(u).
    b = j/50
    if j == 0: A,C = F(1),F(0)
    elif j >= 30:
        A,C = F(1), F(math.ceil(10**7*((math.e/b)**b-1))+1,10**7)
        assert (1+C)**50 >= (F(271828183,100000000)*F(50,j))**j
        assert (50-j)*(1+C) <= 50
    else:
        v = max(a/w,b*math.exp(-1-math.log1p(-b)/b))
        d = (math.e*v/b)**b
        A,C = [F(math.ceil(t*10**7)+1,10**7) for t in (d*(1-b),b*d/v)]
        assert (50*A/(50-j))**(50-j)*C**j >= F(271828183,100000000)**j
    assert A>=1 and C>=0
    d = F(round((float(A)*w+float(C)*a)*10**7),10**7)
    assert d>0
    return A/d,(A+C)/d,log_up(d)-1

def prophet():
    # Integrate the linear interpolant of the sampled H against x exp(-x).
    v = F(H[0],10**9)
    for i in range(1,len(H)):
        l,r = F(i-1,40),F(i,40)
        assert H[i]>=H[i-1]
        v += F(40*(H[i]-H[i-1]),10**9)*((2+l)*expneg(l)-(2+r)*(expneg(r)+F(1,10**24)))
    return v

def online(bonuses):
    D = 10**15
    values = [v*(D//10**9)*40 for v in H]
    # Maintain the maximum of values[i] - i*price at increasing prices.
    hull = []
    for i,v in enumerate(values):
        while len(hull)>=2:
            l,r=hull[-2:]
            if (values[r]-values[l])*(i-r) > (v-values[r])*(r-l):
                break
            hull.pop()
        hull.append(i)
    def call(d,i):
        while i and values[hull[i]]-values[hull[i-1]] <= d*(hull[i]-hull[i-1]):
            i-=1
        j=hull[i]
        return values[j]-j*d,i
    s=t=0
    i=j=len(hull)-1
    for x,y in bonuses:
        u,v=ceil(D*x),ceil(D*y)
        for _ in range(100):
            g,i=call(s,i)
            h,j=call(t-s,j)
            ds=(g+40*u+399999)//400000
            dt=(h+40*v+399999)//400000
            assert (dt<=3*D//10000) and dt>=ds>=0 and s>=t-s>=0
            s,t=s+ds,t+dt
    return F(t,D)

def main():
    assert max(row[0] for row in policy) <= 8*10**7
    assert all(p>=r and q>=s for (p,q),(r,s) in zip(policy,policy[1:]))
    centers = flow()
    P = prophet()
    V = online([(F(0),F(0))]*100)
    assert 1 < P < F(6,5) and V < F(8373,10000)*P
    print("Ratio bracket verified. All 12000 coverage checks passed.")
    lam=F(3,100)
    for j in range(51):
        rows=[line(j,a,w) for a,w in centers]
        V=online([(lam*x,lam*y) for x,y,_ in rows])
        penalty=F(j,50)*(1-log_up(F(j,50))) if j else F(0)
        err=2*((V-F(837,1000)*P)/lam+sum(t for _,_,t in rows)/100)
        err+=log_up(F(1000,324))-1-penalty
        print(j,ceil(err*10**6),flush=True)
        assert err<=-F(13,100)
        assert max(lam*y for x,y,z in rows)<=F(3,10)

if __name__ == "__main__":
    main()
