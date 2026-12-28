"""Independent finite audits of the estimates, support and collision arguments."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product, combinations, combinations_with_replacement
from math import comb
import json

from learner import Search, Words, bound, measure, observations, positions
from demonstrations import mixed, tally


@cache
def monotone(n):
    if not n:
        return ((0,), (1,))
    tab = monotone(n-1)
    return tuple(a+b for a in tab for b in tab if all(x<=y for x,y in zip(a,b)))


def restricted(values, n, fixed, assignment):
    return tuple(values[x] for x in range(1<<n) if x&fixed==assignment)


def changes(f, i):
    return Q(sum(v != f[x^i] for x,v in enumerate(f)),len(f))


def sections():
    """Count the pinning witnesses, including deciding faces with data in a control."""
    labels = tuple(int(mixed(x)) for x in range(1024))
    a,b,c,d,e = (1<<i for i in (7,4,9,1,3))
    masks = a|b|c, c|d|e
    assert all(y <= labels[x|i] for x,y in enumerate(labels) for i in positions(1023))
    count = Counter()
    unique = 0
    for ternary in product((-1,0,1),repeat=10):
        fixed = sum(1<<j for j,t in enumerate(ternary) if t>=0)
        ones = sum(1<<j for j,t in enumerate(ternary) if t==1)
        active = [m for m in masks if not (m&fixed&~ones) and m&ones!=m]
        if active:
            for i in positions(active[0]):
                if not i&fixed:
                    # The zero answer destroys at least one live conjunction.
                    assert sum(not (m&i) for m in active)<len(active)
            count['undecided']+=1
            continue
        free = 1023^fixed
        if labels[ones] == labels[ones|free]:
            count['constant']+=1
            continue
        solved = False
        for r in (1,2):
            for subset in combinations(positions(free),r):
                z = sum(subset)
                if labels[ones|z] or not labels[(ones|free)^z]:
                    count["certificate_"+str(r)]+=1
                    solved = True
                    if r == 2:
                        ways = [sum(sub) for sub in combinations(positions(free),2)]
                        both = (any(labels[ones|s] for s in ways)
                                and any(not labels[(ones|free)^s] for s in ways))
                        if not both:
                            assert fixed == a|b|c|e and ones == a|b|c
                            unique += 1
                    break
            if solved:
                break
        assert solved
    assert sum(count.values())==3**10 and count["certificate_2"]
    assert unique == 1 and count['certificate_2'] == 36
    return dict(count)


def pair_law(accept, data_bits):
    """Enumerate joint law of a fair row and its repaired row, exactly."""
    den = sum(accept)
    a = {(0,0):Q(1)}
    for j in range(data_bits):
        pending = defaultdict(Q)
        i = 1<<j
        for (z,y),mass in a.items():
            low = sum(accept[y::2*i])
            high = sum(accept[y+i::2*i])
            q = Q(high,high+low)
            assert q >= Q(1,2)
            for dz,dy,p in ((1,1,Q(1,2)),(0,1,q-Q(1,2)),(0,0,1-q)):
                if p:
                    pending[z|dz*i,y|dy*i] += mass*p
        a = pending
    for x,num in enumerate(accept):
        assert sum(v for (z,y),v in a.items() if z==x)==Q(1,len(accept))
        assert sum(v for (z,y),v in a.items() if y==x)==Q(num,den)
    assert all(z&~y==0 for z,y in a)
    return a


def coupling():
    laws=events=collisions=0
    for n in (1,2,3):
        for f in monotone(n):
            if not sum(f):
                continue
            for mask in range(1<<n):
                ctrl = list(positions(mask))
                data = list(positions(((1<<n)-1)^mask))
                def word(places,x):
                    return sum(t for j,t in enumerate(places) if x>>j&1)
                sets = [{c for c in range(1<<len(ctrl))
                         if f[word(data,y)|word(ctrl,c)]}
                        for y in range(1<<len(data))]
                a = pair_law([len(t) for t in sets],len(data))
                laws += 1
                e = Q(sum(f),len(f))
                mean = []
                for j,i in enumerate(data):
                    value = sum(v for (z,y),v in a.items() if (y^z)>>j&1)
                    assert value == changes(f,i)/(4*e)
                    mean.append(value)
                repeated=Q(0)
                for ((z,y),u),((t,x),v) in product(a.items(),repeat=2):
                    w = ((y^z)&(x^t)).bit_count()
                    repeated += u*v*w
                    collisions += bool(w)
                    assert len(sets[x]&sets[y])*(1<<len(ctrl)) >= len(sets[x])*len(sets[y])
                    events += 1
                assert repeated==sum(r*r for r in mean)
    return dict(couplings=laws, joint_events=events, repeated=collisions)


def rows():
    """Rebuild Figure 2 and minimize repetitions by assigning missing bits."""
    Z = ("000100","001000","000001","010000")
    Y = ("100110","101001","010101","011010")
    hit = lambda y: all("1" in y[i:i+2] for i in (0,2,4))
    assert all(hit(y) and all(b<=c for b,c in zip(z,y)) for z,y in zip(Z,Y))
    missing = [(row,i) for row,z in enumerate(Z) for i in (0,2,4) if z[i:i+2]=="00"]
    actual = [i+1 for i in range(6) if sum(z[i]<y[i] for z,y in zip(Z,Y))>=2]
    costs = Counter()
    for answers in product(range(2),repeat=len(missing)):
        cnt = Counter(k+b for (_,k),b in zip(missing,answers))
        costs[sum(c>=2 for c in cnt.values())]+=1
    assert actual==[1,5] and min(costs)==2
    # Independent integer convolution of the counts for disjoint requirements.
    checks=0
    for w in (1,2,3):
        for m in (2*(w+1)*2**w, 8*w*2**w):
            for lengths in combinations_with_replacement(range(1,w+1),5):
                hist = [1]
                total = 1
                for i,d in enumerate(lengths):
                    all_arrays = 2**(d*m)
                    poor = sum(comb(m,j)*(2**d-1)**(m-j) for j in range(w+1))
                    assert m*poor <= (w+1)*2**d*all_arrays
                    total *= all_arrays
                    hist = [lo*poor+hi*(all_arrays-poor)
                            for lo,hi in zip(hist+[0],[0]+hist)]
                    assert sum(hist)==total
                    for b in range(i+2):
                        assert 4**(i+1)*sum(hist[:b+1]) <= 2**b*3**(i+1)*total
                        checks += 1
    return dict(start=Z,end=Y,columns=actual,repetitions=sorted(costs.items()),
                independent_counts=checks)


def prefix():
    cases=0
    for w in combinations_with_replacement(range(6),5):
        w = list(reversed(w))
        if not w[0]:
            continue
        for mask in range(1,32):
            control=sum(v for j,v in enumerate(w) if mask>>j&1)
            if not control:
                continue
            size=mask.bit_count()
            P=(sum(w)+control-1)//control
            assert any(P*(mask&((1<<i)-1)).bit_count()>=i
                       for i in range(1,min(5,P*size)+1))
            cases += 1
    tables=statistics=0
    for n in range(1,5):
        for f in monotone(n):
            data = list(enumerate(f))
            mean,scores,scale = measure(observations(data,n),(1<<n)-1,Q(0))
            assert mean==Q(sum(f),len(f))
            for i in scores:
                assert Q(scores[i],scale)==changes(f,i)
                statistics += 1
            plan=bound(n,n,Q(1,64))
            for batch in (False,True):
                tree,info=Search(plan,batch=batch).run(data)
                assert not info["failed"] and not tally(f.__getitem__,n,tree)
                tables += 1
    return dict(prefix_tests=cases, populations=tables, exact_influences=statistics)


def field():
    """Test the nontrivial fixed multiset rather than the full-cube fallback."""
    n = 16
    data = Words(n,Q(1,4))
    assert not data.exact and data.degree==6
    freq = Counter(data)
    assert sum(freq.values())==4096
    # Direct Walsh transform of the multiplicities. Compare with the
    # construction's stronger (n-1)/q bias guarantee.
    spectrum = [freq[x] for x in range(1<<n)]
    step = 1
    while step < len(spectrum):
        for base in range(0,len(spectrum),2*step):
            for x in range(base,base+step):
                a,b = spectrum[x],spectrum[x+step]
                spectrum[x],spectrum[x+step] = a+b,a-b
        step *= 2
    largest = max(abs(x) for x in spectrum[1:])
    assert spectrum[0]==4096 and 64*largest <= 15*spectrum[0]
    # Direct frequency checks for all 3^6 faces on some widely spaced bits.
    chosen = [1<<j for j in (0,1,3,7,10,15)]
    hist=Counter()
    for x,k in freq.items():
        hist[x&sum(chosen)]+=k
    maximum=Q(0)
    for face in product((-1,0,1), repeat=6):
        mask=sum(i for i,b in zip(chosen,face) if b>=0)
        ones=sum(i for i,b in zip(chosen,face) if b==1)
        mass=Q(sum(k for x,k in hist.items() if x&mask==ones),4096)
        maximum=max(maximum,abs(mass-Q(1,1<<mask.bit_count())))
    assert maximum<=Q(1,4)
    # Rounding a long encoding never raises the requested accuracy.
    for eps in (Q(1,8), Q(11,101), Q(1,4)-Q(1,2**4096)):
        plan=bound(n,2,eps)
        assert eps/2 < plan.eps <= eps and plan.eps.numerator==1
    return dict(bits=n, field=64, rows=4096, distinct=len(freq), parities=(1<<n)-1,
                maximum_bias=str(Q(largest,4096)), faces=3**6, maximum_error=str(maximum))


if __name__=="__main__":
    if not __debug__:
        raise ValueError("run without -O")
    print(json.dumps(dict(control_faces=sections(),measurements=prefix(),field=field(),
                          arrays=rows(),distributions=coupling()),indent=2,sort_keys=True))
