"""A lower bound on the unrestricted selection-count recursion with a fixed
cutoff. Integer powers compare f(w) with rational thresholds. This example
tests an intermediate bound and makes no inference by reversing a lower
bound on the difference of infima.
"""
from fractions import Fraction as F
from math import comb


def require(test, what):
    if not test:
        raise ArithmeticError(what)


def cap():
    # At k=5 and M=17, C0=D*c(d,e) has the form a+b*sqrt(85/22).
    x = F(85, 22)
    a = F(1175, 10000)*x/5
    b = F(15265, 100000)-x*(F(15, 1000*25)+F(1, 10*85)+F(103, 1000*289))
    c = F(37465, 100000)
    target = F(37, 100)
    require(b > F(1,400) and c > a and (c-a)**2 > b*b*x, "loss")
    require(target > a and (target-a)**2 > (b-F(1, 400))**2*x, "allowance")
    p = F(81, 200)
    prob = sum(comb(22,i)*p**i*(1-p)**(22-i) for i in range(5))
    value = 17*(1-c/5)*prob - c
    require(value > F(1, 2000), "cutoff")
    print("Upper bounds for the loss estimate and its shifted value", c, target)
    print("Slack in the cutoff test, rounded down in millionths", value*10**6//1)


def origin(R):
    # The state scale is R. Each j corresponds to w=j/R.
    # Write r=floor(R*f(w)), so r^16 <= (16R)^16*(j/(17R))^17.
    scale = (17*R)**17
    unit = (16*R)**16
    low = [0]*(16*R+1)
    first = [0]*(16*R+1)
    r = 0
    for j in range(16*R+1):
        u = unit*j**17
        if (r+1)**16*scale <= u:
            r += 1
        require(r**16*scale <= u < (r+1)**16*scale, "power enclosure")
        low[j] = r
        first[j] = (81*j + 119*(R+r+1) + 199)//200
        require(first[j] > j, "strict predecessor")
    # A smaller feasible w gives lower bounds on both child arguments.
    j = 0
    pairs = []
    for i in range(first[0], 16*R+1):
        while first[j+1] <= i:
            j += 1
        require(first[j] <= i and j < i, "grid predecessor")
        pairs.append((j, low[j]))
    H = 1 << 28
    prev = [i*H for i in range(16*R+1)]
    for _ in range(16):
        now = [0]*first[0]
        for j,r in pairs:
            now.append((81*now[j]+119*prev[r])//200)
        prev = now
    return F(prev[-1], R*H)


if __name__ == "__main__":
    cap()
    result = origin(32768)
    print("Lower bound on the unpriced cost", result)
    require(result == F(101860615635, 274877906944), "backward root")
    require(result > F(37056, 100000), "cost")
    print("Lower bound in billionths", result*10**9//1)
