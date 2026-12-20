"""Audit rational bounds and exceptional length ranges in the proof."""
from fractions import Fraction as F
from math import ceil

checks = 0


def need(ok, *data):
    global checks
    if not ok:
        raise ArithmeticError(data)
    checks += 1


def moore(d):
    return 2*sum((F(d)-1)**i for i in range(8))


def above(c, e, v):
    """Test c * 2**e > v without approximating fractional powers."""
    r = F(e)
    need(F(c)**r.denominator * 2**r.numerator > F(v)**r.denominator, c, e, v)


def level(l):
    need(l >= 16 and l % 2 == 0, l)
    for k, start in enumerate((28,48,72,88,112,136,152),3):
        if l < start:
            return k
    return 10 + (l-152)//24


def levels():
    # Once half the length is in the regular tail, increasing l by 48
    # gains two levels and raises any of these half-length bounds by one.
    for l in range(16,352,2):
        k = level(l)
        if l >= 40:
            need(level(l-24) < k, l)
        for i, start in enumerate((28,88,136)):
            if l >= start:
                x = (l//2 + 4*i + 4)//2*2
                need(level(x)+i+1 <= k, i,l,x)
        if l >= 304:
            need(level(l+48) == k+2)
            for increment in (4,8,12):
                x = (l//2+increment)//2*2
                need(level(x+24) == level(x)+1)
    # For all 56(i+1) <= l, both candidate lengths save 24(i+1).
    need(28 >= 4+24 and 56 >= 12+24 and 56 >= 6+24)
    need(304*32 >= 56*152)
    need(F(11,4)-F(10,174) >= F(5,2) and F(5,2)**4 > 2**5)


def walks(d, r, limit):
    d = F(d)
    need(d*(d-1)**(r-1) > limit, d,r,limit)


def selection():
    lower = 0
    for i, (d,target,logcap) in enumerate([
        ('3.75',3736,F(12)), ('3.88',5034,F(25,2)),
        ('3.915',5443,F(25,2)), ('3.92',5504,None)]):
        need(moore(d) > target)
        if logcap:
            above(1, logcap, target+1)
            lower = 4-34*logcap/(target+1)
            need(lower > F(('3.88','3.915','3.92')[i]))
    # ln(2) > 2*(1/3+1/81) by the positive series for 2 atanh(1/3).
    l2 = F(56,81)
    need(68/(5500*l2) < F(18,1000))
    need(68/(2**25*l2) < F(1,1000))
    need(34*12 < F(2750,4))
    above(1,F(311,25),5500)
    for s, a, k, r, limit, d in [
        (5500,F(311,25),3,13,13,'2.94'),(2**13,F(13),3,13,16,'3.35'),
        (2**16,F(16),4,16,20,'3.6'),(2**20,F(20),4,16,25,'3.96')]:
        z = 3**(k-1)*34*a
        need(z < 2*s and 4-z/(s-z/2) > F(d) and level(2*r) <= k)
        walks(d,r,2**limit)
    need(2**100 < F(9,5)**119 and F(16,15)*F(9,5) == F('1.92'))
    need(F(5,4)*25-F(3,2) >= F('1.19')*25)
    # The logarithmic derivative is bounded above by
    # 90/(90y-350) - (1-5*log_2(3)/24)*ln(2).
    need(3**5 < 2**8)
    need(F(90,90*25-350) < F(2,3)*l2)
    for y,k in [(F(25),8),(F(136,5),9),(F(152,5),10)]:
        above('0.128', y, 3**(k-1)*(90*y-350))
    above('0.001',25,90*25-350)
    need(2-F(129,2*936) > F('1.92'))


def dense():
    need(F(3736)**17 > 2**201)
    y0 = F(201,17)
    need(17*y0-27 >= 174 and (17*y0-27)/2 > 5*y0)
    need(604 <= 90*(y0-F(9,2)))
    need(2*56*4 <= 90*5 and 90*F(9,2)-54 >= 350)
    for y,d,maxlog in [(16,'3.39',19),(19,'3.92',25)]:
        p = F(90*y-350)
        need(4-28*p/(2**y-27*p/2) > F(d))
        walks(d,16,2**maxlog)
    for x,d,nextx in [(3736,'3.84',4598),(4598,'3.87',4922)]:
        need(4-F(590,x) > F(d) and moore(d)>nextx)
    for p,x,d,maxlog in [(268,4922,'3.08',14),(600,2**14,'3.3',16)]:
        need(4-F(10*p+486,x-F(9,2)*(p+54)) > F(d))
        need(4*F(53*p-332,63*p+154) > F(d))
        walks(d,13,2**maxlog)


def small():
    need(232*9 > 2000)
    need(F(249,1000)*(9*175-52) > 370 and 249*9 > 2000)
    for p,x,d,nextx in [(175,511,'3.27',1108),(268,1108,'3.49',1900),
                        (268,1900,'3.7',3000)]:
        need(4-F(2*p+20,x)-F(1,1000)>F(d) and moore(d)>nextx)
    need(249*3000>556000)
    # Direct elimination with exact rational envelopes at each stage.
    pmax,xcap = 174,1656
    for threshold,nextp,nextx in [('3.44',174,680),('3.1',174,418),('3',174,375),
              ('2.9',84,175),('2.7',42,82),('2.5',21,42),('2.3',14,29),('2.2',12,25)]:
        d = F(threshold)
        need(moore(d)>xcap)
        feasible = []
        for p in range(pmax+1):
            xmax = ceil((2*p+20)/(F('3.982')-d))-1
            lower = (5*p-27)/d
            if threshold == '2.9':
                if p > 52 and (4-d/2)*lower-p-10 >= d*xmax/2:
                    continue
            elif d < F('2.9') and lower >= 11+(d-2)*xmax:
                continue
            feasible.append((p,xmax))
        need(feasible and all(p<=nextp and x<nextx for p,x in feasible),d)
        pmax,xcap = nextp,nextx
    need(moore('2.16')>25 and F('.16')*25==4)
    need(F(5*11-27,2)>13 and 1982*22>42000)
    need(moore(F(44,21))>21 and F('.018')*21 < 2)
    for t in range(11):
        for eps in (0,1):
            for p in range(13):
                if p+t>=16 and 5*p <= 4*t+9*eps-2:
                    need(t>6 and p<=t and (eps or p<=min(7,t-2)))
                spare = t+2*eps-p-2
                if spare >= 0 and (eps or p<3 or spare):
                    need(p<=t and (eps or p<=min(7,t-2)))
                if spare >= 1+2*eps:
                    need(t>=p+3)
    need(1982*12+2000>24000)


if __name__ == "__main__":
    for part in (levels, selection, dense, small):
        part()
        print("checked", part.__name__)
    print("PASS", checks, "rational and integer comparisons")
