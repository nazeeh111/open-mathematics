"""A primitive reflection on a skew word forces 36 constant triples.

Check the two possible skew column patterns, the valuation at 73 and
the bound on the possible sign changes in the remaining pattern.
"""
from collections import Counter
from itertools import product,combinations
from math import isqrt
from cosines import table
from periods import Z,det,valuation

if not __debug__:
    raise SystemExit("Run Python without -O.")
LIMIT = 44733500


def vectors(cs):
    # Contribution of an opposite pair with coefficient +3 at j.
    return [tuple(6*(cs[(111+9*j*d)%333]-cs[(111-9*j*d)%333])
                  for d in range(1,19)) for j in range(1,19)]


def halves(forms,coeffs):
    # Enumerate all sign choices by successive doubling. The entries
    # have absolute value 1, except at the one or two marked pairs.
    a = [((),(0,)*18)]
    for f,c in zip(forms,coeffs):
        a = [(s+(k,),tuple(t+k*v for t,v in zip(u,f)))
             for s,u in a for k in (c,-c)]
    return a


def scan():
    z = vectors(table())
    trial = Counter()
    hits = Counter()
    patterns = set()
    # This time fix the heavy pair at position 1 and keep both of
    # its signs. In the ordinary case keep both signs at 1 as well.
    for count in range(3):
        for j in (range(1,18) if count==2 else [None]):
            sizes = [1]*18
            if count:
                sizes[0] = 3
            if count==2:
                sizes[j] = 3
            a = halves(z[:9],sizes[:9])
            b = halves(z[9:],sizes[9:])
            trial[count] += len(a)*len(b)
            for u,x in a:
                for v,y in b:
                    if abs(x[0]+y[0])>LIMIT or abs(x[1]+y[1])>LIMIT:
                        continue
                    if any(abs(i+k)>LIMIT for i,k in zip(x,y)):
                        continue
                    hits[count] += 1
                    s = (0,)+u+v+tuple(-t for t in (u+v)[::-1])
                    patterns.add(max(tuple(s[h*i%37] for i in range(1,19))
                                     for h in range(1,37)))
    print("reflection inputs",dict(trial),"passing",dict(hits),flush=True)
    assert trial=={0:262144,1:262144,2:4456448} and hits=={0:40}
    return patterns


def other(u):
    # Matrix of multiplication by T in the real period basis z^j+z^-j.
    a = [1]+[3*v for v in u[1:]]
    c = [sum(v*a[i-j] for i,v in enumerate(a)) for j in range(37)]
    t = [668*(j==0)-55-v for j,v in enumerate(c)]
    assert all(x%4==0 for x in t)
    t = [v//4 for v in t]
    b = [[t[i-j]+t[i+j]-2*t[j] for j in range(1,19)] for i in range(1,19)]
    n = det(b)
    assert n==251979314523335939006245233492679 and valuation(n,73)==1
    assert 73%37==36
    print("excluded norm",n,"valuation at 73",valuation(n,73),flush=True)


def exceptional(u):
    f = vectors(table())
    base = [sum(u[j+1]*v[k] for j,v in enumerate(f)) for k in range(18)]
    cases = 0
    sharp = 10**9
    for size in range(1,5):
        for indices in combinations(range(18),size):
            cases += 1
            peak = max(abs(a-3*sum(u[j+1]*f[j][k] for j in indices))
                       for k,a in enumerate(base))
            assert peak>LIMIT
            sharp = min(peak,sharp)
    print("nonempty change sets",cases,"smallest peak",sharp,flush=True)
    assert cases==4047
    for j in range(1,37):
        c = sum(u[i]*u[i-j] for i in range(37))
        assert c == (-7 if pow(j,18,37)==1 else 5)
    # Square the positive endpoints. Bound the high and low
    # amplitudes from below and the permitted amplitude from above.
    assert 6082762**2 < 37*10**12 < 6082763**2
    assert 8572**2 < 37*10**6+6*6082762
    assert 709**2 < 37*10**6-6*6082763
    assert 25827**2 > 667*10**6
    assert (25827-3*8572)*(25827-3*709) < 3*10**6


def run():
    assert isqrt(2001*10**12)+666<LIMIT
    s = scan()
    assert len(s)==2
    for u in sorted(s):
        print('opposite pairs',''.join('+' if y>0 else '-' for y in u))
        a = (0,)+u+tuple(-x for x in u[::-1])
        if all(a[Z[j]]==(1,1,-1,-1)[j%4] for j in range(36)):
            exceptional(a)
        else:
            other(a)


if __name__=='__main__':
    run()
