"""Check the quadratic estimate by exact polarization and the spectral bound."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement

# Names here correspond to [H+, H-, H0, L+, L0, t].
points = [(0, 0, 0, 0, 0, 1), (0, 1, 0, 0, 0, 1),
          (1, 0, 0, 0, 0, 1), (1, 1, 0, 0, 0, 1),
          (0, 0, 0, 1, 0, 1), (0, 1, 0, 1, 0, 1),
          (0, 0, 0, 0, 0, 0), (0, 0, 2, 0, 0, 0),
          (0, 0, 0, 0, 1, 0), (0, 0, 1, 0, 1, 0)]
gram = [(301, -57, 121), (116, 259, -73), (-110, -240, 99),
        (-313, 92, -44), (-130, -158, 208), (-277, 150, 47),
        (235, -148, -199), (-160, -5, -252), (49, -300, -107),
        (-271, -218, -77)]


def value(v):
    x, y, z, q, w, t = v
    p, s, u = t-x-q, t-y, 1-2*t-z-w
    a, b = x+y+z, q+w
    assert min(x, y, z, q, w, t, p, s, u, Q(1,2)-t-w) >= 0
    # Index the nine classes by (level, row difference).
    mass = {(1,1): x, (1,-1): y, (1,0): z,
            (0,1): p, (0,-1): s, (0,0): u,
            (-1,1): q, (-1,-1): 0, (-1,0): w}
    assert sum(mass.values()) == 1
    total = 0
    for (i, r), mi in mass.items():
        for (j, v), mj in mass.items():
            if i <= j:
                continue
            coef = (r+v)*(j-i)
            total += mi*mj*(coef if i-j == 2 else abs(coef))
    pairs = (y+z)*s+y*u
    B = total-Q(2,5)*(pairs-a*((1-a)/2-b))
    return Q(149,100)*B + (2*t+a+b-(a-b)**2)/16


def check():
    if not __debug__:
        raise RuntimeError('enable assertions')
    def error(t):
        return t/(1-t*t)-Q(149,100)*t
    v = Q(9,25)
    slope = (1+v*v)/(1-v*v)**2-Q(149,100)
    intercept = error(v)-v*slope
    assert slope >= 0 and intercept >= -Q(1,8)
    assert 2/Q(314,100) < Q(637,1000)
    assert error(Q(637,1000)) < Q(1,8)
    print('tangent at',v,'slope',slope,'intercept',intercept,'endpoint',error(Q(637,1000)))
    vertices = [tuple(Q(i,2) for i in vector) for vector in points]
    slack = []
    for i,j in combinations_with_replacement(range(10),2):
        a,b = vertices[i], vertices[j]
        mid = tuple((x+y)/2 for x,y in zip(a,b))
        polar = 2*value(mid)-(value(a)+value(b))/2
        dot = Q(sum(x*y for x,y in zip(gram[i],gram[j])),500**2)
        margin = Q(497,1000)-polar-dot
        assert margin > 0
        slack.append((margin,i,j))
    m,i,j = min(slack)
    print('pairs',len(slack),'least slack',m,'at rows',i,j)
    threshold = Q(499,500)
    bound = 2*(Q(497,1000)*threshold+Q(11,10)*(1-threshold))
    assert bound < threshold
    print('threshold',threshold,'upper bound',bound,'slack',threshold-bound)


if __name__=='__main__':
    check()
