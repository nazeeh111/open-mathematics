"""Independent arithmetic audit of the three bounds in the pinned distance proof."""
from pathlib import Path
import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

def read_multipliers(name, count):
    data = json.loads(Path(__file__).with_name(name+'.json').read_text())
    if len(data) != count or not all(type(v) is int for v in data):
        raise ValueError(name)
    return data

@lru_cache(None)
def column(length, weight):
    polynomial = [1]
    for position in range(length):
        factor = -1 if position < weight else 4
        polynomial = [x + factor*y for x, y in zip(polynomial+[0], [0]+polynomial)]
    return polynomial

def ordinary(rank):
    n = 2*rank+2
    scale = 10**32
    mu = read_multipliers('bound'+str(rank), n+1)
    total = 0
    for weight in range(n+1):
        primal = scale * (rank == 9 and weight == n) - sum(x*y for x,y in zip(mu, column(n,weight)))
        dual = scale * (rank == 10 and weight == 5) + 5**rank * mu[weight]
        if weight == 0:
            total += primal + dual
        if weight >= 8 and (rank != 10 or weight != n):
            total += min(0,primal)*5**rank
        if weight >= 5:
            total += min(0,dual)*5**(n-rank)
    print('ordinary', rank, total, '/', scale)
    return total

def local(s):
    # Partition all local words by the residual after cancelling coordinates 0 and 4.
    grouped = defaultdict(lambda: [0]*8)
    primal = [0]*8
    dual = [0]*8
    for word in product(range(5), repeat=7):
        a,b,c,d,e,f,g = word
        w = sum(x != 0 for x in word)
        dual[w] += 1
        if (a+b+e+f+g)%5 == (c+d+e+f+s*g)%5 == 0:
            primal[w] += 1
        x = a
        y = e-a
        key = ((b-x)%5,(c-y)%5,(d-y)%5,(f-x-y)%5,(g-x-s*y)%5)
        grouped[key][w] += 1
    assert len(grouped) == 5**5 and all(sum(h)==25 for h in grouped.values())
    H = tuple(grouped[(0,)*5])
    assert H == (1,0,0,0,0,12,4,8)
    assert sum(primal) == 5**5
    for i in range(8):
        assert 25*primal[i] == sum(h*column(7,j)[i] for j,h in enumerate(H))
    return Counter(map(tuple, grouped.values())), primal, dual, H

def split():
    scale = 10**35
    mu = read_multipliers('split10-7',145)
    results = [local(s) for s in [2,3,4]]
    assert results[0] == results[1] == results[2]
    counts, primal, dual, H = results[0]
    print('slopes 2,3,4 give identical',len(counts),'histograms with matching frequencies')
    print('local primal',primal,'dual',dual)
    mw = [mu[i*16:i*16+16] for i in range(8)]
    p,d,t = mu[128:136], mu[136:144], mu[-1]
    total = t + 5**5*sum(p[i]*primal[i]+d[i]*dual[i] for i in range(8))
    for a,b in product(range(8),range(16)):
        if 0 < a+b < 8:
            continue
        k = column(7,a)
        l = column(15,b)
        c = scale*(a+b==22) - p[a] - sum(k[i]*l[j]*mw[i][j] for i,j in product(range(8),range(16)))
        total += c if a+b==0 else min(0,c)*5**10
    for j in range(16):
        for hist in counts:
            if j==1 or (j==0 and hist!=H) or (j>=2 and any(hist[:max(0,5-j)])):
                continue
            c = sum(h*(5**10*mw[i][j]-d[i]) for i,h in enumerate(hist))
            # N[0,H]=1 was already imposed as an equality with multiplier t.
            # Compare the certificate's uniform box relaxation to using it twice.
            r = c-t if j==0 else c
            penalty = min(0,r)*5**10
            total += penalty
            if j==0:
                improvement = r - penalty
    print('split with N[0,H] fixed again',total+improvement,'/',scale)
    print('split',total,'/',scale)
    return total

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    assert ordinary(9) == 605528402734454517009521479532937216
    assert ordinary(10) == 65160095515118439691352662681780224
    assert split() == 235265250854102736018135680650946155762
