"""Another calculation of the two-choice coefficient, from the trial table.

This check uses a common convex hull of the two sets of lines, closed
transitions for the trial probabilities, and integral bounds on the true
rates in place of tests at selected nodes. It uses the previous bounds
on both sides of beta_2 and the earlier visit estimates. The paper
justifies the analytic transfers and tails used by both computations.
"""
from bisect import bisect_left
from hashlib import sha256
from pathlib import Path

P = 10**14
S = 10**54
LOW, HIGH = 83714008880000, 83714008960000
FILE = Path(__file__).resolve().parents[2]/"adjacent-differences/anc/trial.txt"


def insist(t, label):
    if not t:
        raise ArithmeticError(label)


def up(x, y):
    insist(y > 0, "positive divisor")
    return -((-x)//y)


def exponential(p, q):
    """Enclose exp(-p/q). Return numerators at denominator S."""
    insist(p >= 0 and q > 0, "exponent")
    if p >= 96*q:
        return 0, S//10**36
    a = q << 70
    lo = (a-p)*S//(a+p)
    for _ in range(69):
        lo = lo*lo//S
    return lo, min(S, lo + S//10**29)


def control(rates, N):
    # Propagate rigorous lower and upper endpoints by the triangular
    # transition formula. Each row is (w_lower,w_upper,v_lower,v_upper).
    x, y, z, t = 0, 0, S, S
    visits = []
    for i in reversed(range(len(rates))):
        a, b = rates[i]
        insist(b > a > 0, "transition")
        lo, hi = exponential(a*(2*i+1), N*P)
        ll, hh = exponential(b*(2*i+1), N*P)
        insist(lo > hh, "exp separation")
        low, high = (lo-hh)*b//(b-a), up((hi-ll)*b, b-a)
        x, y, z, t = ((lo*x+low*z)//S, up(hi*y+high*t, S), ll*z//S, up(hh*t, S))
        insist(0 <= x <= y and 0 < z <= t and max(y-x, t-z)*10**17 < S, "visit width")
        visits.append((x, y, z, t))
    visits.reverse()
    return visits


def hull(nodes):
    # The largest convex minorant in slope coordinates.
    pts = []
    for d, g in sorted(set((pair[j], pair[j+2]) for pair in nodes for j in (0, 1))):
        if pts and g >= pts[-1][1]:
            continue
        while len(pts) >= 2:
            f, a = pts[-2]
            l, b = pts[-1]
            if (g-b)*(l-f) > (b-a)*(d-l):
                break
            pts.pop()
        pts.append((d, g))
    insist(pts[0][0] == 0, "constant segment")
    value = 0
    # Integrate from the smallest to the largest slope. Each active
    # line contributes the difference of two elementary tail integrals.
    def primitive(d, g, p, q):
        factor = (p+q)*q*g + (p*p+2*p*q+2*q*q)*d
        x, y = exponential(p, q)
        return x*factor//(q*q), up(y*factor, q*q)
    for j,(d,g) in enumerate(pts):
        if j+1 < len(pts):
            f, h = pts[j+1]
            value += primitive(d, g, g-h, f-d)[0]
        else:
            value += S*(g+2*d)
        if j:
            f, h = pts[j-1]
            value -= primitive(d, g, h-g, d-f)[1]
    insist(value > 59766224943*(P*S//10**11), "trial prophet")
    print("Hull size", len(pts), "prophet lower floor at 1e-12", value*10**12//(P*S))
    return pts, value


def intercept(pts, d):
    j = bisect_left(pts, (d, -1))
    if j == len(pts):
        return pts[-1][1]*P
    x, a = pts[j]
    if x == d:
        return a*P
    insist(j, "negative slope request")
    y, b = pts[j-1]
    return up(P*((x-d)*b + (d-y)*a), x-y)


def defect(nodes, N, price):
    # Integral errors for d'=g, (d+e)'=h. Work with the primitives
    # at both ends of every cell, plus the parabolic deviation.
    u = v = a = b = 0
    for j in range(len(nodes)-1):
        x, y, g, h = nodes[j]
        X, Y, G, H = nodes[j+1]
        width = 2*j+1
        U = u + 4*width*(g+G) - 8*N*(X-x)
        V = v + 4*width*(h+H) - 8*N*(X+Y-x-y)
        a = max(a, max(abs(u),abs(U)) + width*abs(g-G))
        b = max(b, max(abs(v),abs(V)) + width*abs(h-H))
        u, v = U, V
    cost = 8*N*sum(nodes[-1][:2]) + 2*a + b + abs(v)
    d = up((cost*P*S-8*N*LOW*price)*10**12,8*N*P**2*S)
    insist(0 < d <= 430, ("trial defect", d))
    print("Integrated error ceiling in trillionths", d)
    return d


def check(filename=FILE):
    text = filename.read_bytes()
    insist(sha256(text).hexdigest() == "3e0c1c724c7dab1bfac9d18e0ecba92488a79023e49618fca4d0339f4d485de7",
           "trial data")
    rows = [tuple(map(int,line.split())) for line in text.splitlines()]
    n, = rows.pop(0)
    N = n*n
    insist(n == 65536 and len(rows) == 2*n+1, "dimension")
    rates, nodes = rows[:n], rows[n:]
    insist(all(x >= y and p >= q for (x,p),(y,q) in zip(rates,rates[1:])), "monotone rates")
    pts, price = hull(nodes)
    gap = defect(nodes,N,price)
    visits = control(rates,N)
    # The shifts differ from the first calculation. Use both sets of
    # supporting lines even when bounding one of the two rates.
    weights = ((0,210,65371,245,0),(1,1240,n,395,1),(0,38000,n,1090,2),(1,38000,n,620,2))
    payments = [0]*4
    L = U = I = J = A = B = 0
    log1 = log2 = log3 = 0
    energy = diag = 0
    rho = [P-(g*P//h) for _,_,g,h in nodes]
    primitive = [0]
    for i in range(n):
        primitive.append(primitive[-1] + (2*i+1)*(min(rho[i],rho[i+1])-1))
    for i in range(n):
        t = i*i
        end = (i+1)**2
        width = end-t
        a, b = rates[i]
        d,e,g,h = nodes[i]
        D,E,G,H = nodes[i+1]
        x,y,z,u = visits[i]
        # Prior bound on the error, 0.0011 at the left endpoint and
        # the exact speed bound within this cell.
        buf = up(width*(a+b)*S,P*N)+11*S//10000
        low = [x-buf,z-buf]
        high = [y+buf,u+buf]
        if 1000*t < N <= 1000*end:
            insist(100*low[0]>26*S and 100*high[0]<28*S and
                   1000*low[1]>25*S and 1000*high[1]<32*S,"early visits")
        if t*1000<N:
            low = [S//4,24*S//1000]
            high = [3*S//10,32*S//1000]
        for k, (j,l,r,tau,mode) in enumerate(weights):
            if not l<=i<r:
                continue
            w = (P,max(rho[i],rho[i+1]),0)[mode]
            if mode != 2:
                insist(low[j] > 0 and w > 0, "weight conversion")
            step = (up(w*tau*S,10**8*low[j]) if mode!=2 else P*tau//10**8)
            insist(0 < step <= nodes[i][j], "shift inside trial range")
            penalty = 0
            for f in (nodes[i],nodes[i+1]):
                xv,hv=f[j],f[j+2]
                penalty+=max([0]+[intercept(pts,xv-s)-hv*P-rates[i][j]*s
                                  for s in (-step,step)])
            payments[k] += width*penalty*high[j]
        # The three derivative bounds. Endpoints of the cell bracket
        # the reciprocals of the calls and their ratio.
        A1 = (N*(g-G)*P//g-width*a, up(N*(g-G)*P,G)-width*a)
        A2 = (N*(h-H)*P//h - up(width*b*max(rho[i],rho[i+1]),P),
              up(N*(h-H)*P,H) - width*b*(min(rho[i],rho[i+1])-1)//P)
        log1 += max(-A1[0],A1[1])
        log2 += max(-A2[0],A2[1])
        log3 += max(A1[1]-A2[0],A2[1]-A1[0])
        L += width*(min(rho[i],rho[i+1])-1)
        U += width*max(rho[i],rho[i+1])
        el,eh=exponential(a,P)
        # Use the two extreme endpoint calls.
        I += width*G*a**3*el
        J += width*g*a**3*eh
        if t*10000 >= 3484*N:
            A += width*(x-55*S//100000)
        if end*10000 >= 3465*N:
            B += width*(y+55*S//100000)
            insist(width*(a+b)*4000 <= N*P, "late variation")
        # Monotonicity and the integrated rate errors bound both rates
        # from below. Integrate just to the right of this cell.
        if 100*t>=2*N and 10*end<=9*N:
            j=i+701
            insist(i+1 < j <= n and primitive[j] > primitive[i+1], "integration interval")
            step1=up(P*5*N,10000*(j*j-end))
            step2=up(P*P*3*N,10000*(primitive[j]-primitive[i+1]))
            for r,occ,call in [(rates[j-1][0]-step1,low[0],G*99945//100000),
                               (rates[j-1][1]-step2,low[1],(H*99911-g*100055)//100000)]:
                insist(occ > 0 and call > 0, "positive visit and speed")
                energy+=width*t*occ*call*max(0,r)
                val=max(r,P)
                # Exponential reciprocal from above, for a lower bound
                # on exp(val)/val.
                _,q=exponential(val,P)
                insist(q > 0 and val >= P, "reciprocal exponential")
                diag+=width*t*(N-end)*occ**2*call*(P**2*S//(val*q))
    prec=2*N*P**2*S
    tests=[up((v+gap*(prec//10**12))*10**14,prec*key[3])
           for key,v in zip(weights,payments)]
    print("Four rate error ceilings in millionths", *tests)
    insist(all(x<=y for x,y in zip(tests,(340,240,85,185))), "rate errors")
    insist(all(x*10**6<y*N*P for x,y in zip((log1,log2,log3),(25,31,55))), "log errors")
    insist(34743*N*P<10**5*L<=10**5*U<34747*N*P,"time")
    insist(15033*N*P**5*S<10**5*LOW*I<=10**5*HIGH*J<15035*N*P**5*S,
           ("integral",10**8*LOW*I//(N*P**5*S),10**8*HIGH*J//(N*P**5*S)))
    insist(N*HIGH*(1000*S-2068*exponential(1068,1000)[0]) < 1000*P*A <= 1000*P*B <
           N*LOW*(1000*S-2076*exponential(1076,1000)[1]),"terminal rate")
    print("Moment and diagonal lower floors in millionths",
          energy*10**6//(N**2*S*P**2),diag*10**6//(N**3*S**2*P*HIGH))
    insist(energy*100>8*N*N*S*P**2 and
           diag*1000>70*N**3*S**2*P*HIGH,"thinning comparison")
    print("All alternative checks passed.")


if __name__ == "__main__":
    check()
