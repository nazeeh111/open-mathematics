"""Direct small-market replay for the bounds on exchange histories.

This file does not import the two arithmetic checkers. It uses integer
weights in trillionths. No random seed, solver or nonstandard package.
"""
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

if not __debug__:
    raise SystemExit("run with assertions enabled")

unit = 10**12
precision = 10**22

def read_rows(name):
    raw = Path(name+'-weights.txt').read_text().splitlines()
    return [(0,)*5]+[tuple(map(int,row.split())) for row in raw[:-1]]

main = read_rows("two-way")
fixed = read_rows("delay")

@cache
def exp_low(u):
    """Integer lower approximation to precision*exp(u/(2*unit))."""
    assert u > 0
    t = (precision*u)//(2*unit*256)
    x = precision
    for i in range(20,0,-1):
        x = precision+t*x//(i*precision)
    for _ in range(8):
        x = x*x//precision
    return x

def flip(p):
    r = [None]*len(p)
    for i,j in enumerate(p):
        assert r[j] is None
        r[j] = i
    return tuple(r)

def execute(start, word):
    p = list(start)
    seen = [{j} for j in p]
    for event in word:
        assert len(set(event)) == len(event) >= 2
        old = [p[i] for i in event]
        for i,w in zip(event,old[1:]+old[:1]):
            assert w not in seen[i]
            p[i] = w
            seen[i].add(w)
    return tuple(p)

def supporting(n,word):
    """Reconstruct the past of each event and both personal lines."""
    p = list(range(n))
    lines = [[] for _ in range(2*n)]
    past, support, people, meetings = [], [], [], []
    for t,event in enumerate(word):
        old = [p[x] for x in event]
        touched = list(event)+[n+y for y in old]
        a = 1 << t
        for x in touched:
            if lines[x]:
                a |= past[lines[x][-1]]
            lines[x].append(t)
        past.append(a)
        people.append(touched)
        men = {v for j,m in enumerate(word[:t+1]) if a>>j & 1 for v in m}
        women = {v-n for j,w in enumerate(people) if a>>j & 1 for v in w if v>=n}
        assert men == women
        support.append(men)
        for x,y in zip(event,old[1:]+old[:1]):
            p[x] = y
            i,j = len(lines[x]),len(lines[n+y])
            u = next(k for k,e in enumerate(lines[x],1) if y in support[e])
            v = next(k for k,e in enumerate(lines[n+y],1) if x in support[e])
            s = len(men)
            assert u+v <= s and max(i,j) < s
            meetings.append((i,j,u,v,s))
    return lines,past,support,people,meetings

def test_direction(n,word,rows):
    """Test the payment before summing, then the actual deletion losses."""
    lines,past,support,people,meetings = supporting(n,word)
    W,G,H = [0],[0],[0]
    for i in range(1,n):
        h,g,b = rows[i][:3]
        W.append(W[-1]+h)
        G.append(G[-1]+g)
        H.append(H[-1]+(i+1)*h+b)
    def net(i,s,u):
        h,g,b = rows[i][:3]
        extra = rows[i][3]*max(0,s-rows[i][4]) if rows is main else 0
        return (h-g)*max(0,s-max(i+1,4))+G[i-1]-G[u-1]-b-extra
    for i,j,u,v,s in meetings:
        assert net(i,s,u)+net(j,s,v) >= 0

    def cost(mask):
        return sum(W[sum(not (mask>>j&1) for j in line)] for line in lines)
    initial = cost(0)
    den = num = 1
    future = [sum(1<<j for j,a in enumerate(past) if a>>i&1)
              for i in range(len(word))]
    total = good = 0
    for line in lines[:n]:
        if line:
            e = line[0]
            p,q = initial-cost(past[e]), initial-cost(future[e])
            total += q
            a = exp_low(p)
            den *= a
            num *= a-precision
            good += (a-precision)*exp_low(q) >= a*precision
    weight = sum(len(support[t])*rows[i][0] for line in lines
                 for i,t in enumerate(line,1))
    assert total == weight
    budget = sum(H[len(line)] for line in lines)
    for line in lines:
        for i,t in enumerate(line,1):
            s = len(support[t])
            if i <= 2:
                budget += rows[i][0]*min(s-i-1,3-i)
            if rows is main:
                budget += rows[i][3]*max(0,s-rows[i][4])
    assert budget <= total
    return num,den,total,good

def audit(n,word):
    execute(range(n),word)
    if not word:
        return
    reverse = [tuple(reversed(e)) for e in reversed(word)]
    execute(range(n),reverse)
    p,q,s,g = test_direction(n,word,main)
    v,w,t,k = test_direction(n,reverse,main)
    assert g+k >= 1 and exp_low(s+t)*p*v >= precision*q*w
    for seq in (word,reverse):
        p,q,s,g = test_direction(n,seq,fixed)
        assert g >= 1 and exp_low(s)*p >= precision*q

def histories(n):
    events = [(u[0],)+v for k in range(2,n+1) for u in combinations(range(n),k)
              for v in permutations(u[1:])]
    def go(p,seen,word):
        yield word
        for e in events:
            nex = [(x,p[y]) for x,y in zip(e,e[1:]+e[:1])]
            if any(y in seen[x] for x,y in nex):
                continue
            old = p.copy()
            for x,y in nex:
                p[x]=y
                seen[x].add(y)
            yield from go(p,seen,word+[e])
            for x,y in nex:
                p[x]=old[x]
                seen[x].remove(y)
    yield from go(list(range(n)),[{x} for x in range(n)],[])

def count_ideals(n,word):
    past = supporting(n,word)[1]
    @cache
    def count(mask):
        if not mask:
            return 1
        j = mask.bit_length()-1
        return count(mask^(1<<j))+count(mask & ~past[j])
    return count((1<<len(word))-1)

def recover(m,w,perms):
    """Compute the stable family by the blocking-pair test and recover its labels."""
    n = len(m)
    stable = []
    for mu in perms:
        if not any(m[i][mu[j]] < m[i][mu[i]] and w[mu[j]][i] < w[mu[j]][j]
                   for i in range(n) for j in range(n)):
            stable.append(mu)
    assert stable
    lists = [sorted({p[i] for p in stable},key=m[i].__getitem__) for i in range(n)]
    updates = {}
    for i,line in enumerate(lists):
        for j,partner in enumerate(line[1:],1):
            C = tuple(l for l,p in enumerate(stable) if p[i] in line[j:])
            updates.setdefault(C,{})[i] = partner
    initial = tuple(x[0] for x in lists)
    mu = list(initial)
    word,labels = [],[]
    for C in sorted(updates,key=lambda z:(-len(z),z)):
        back = flip(mu)
        moves = {i:back[y] for i,y in updates[C].items()}
        assert set(moves) == set(moves.values())
        while moves:
            x = min(moves)
            e = []
            while x in moves:
                e.append(x)
                x = moves.pop(x)
            assert x == e[0]
            word.append(tuple(e))
            labels.append(C)
        for i,y in updates[C].items():
            mu[i] = y
    assert execute(initial,word) == tuple(x[-1] for x in lists)
    _,past,_,people,_ = supporting(n,word)
    assert sum(map(len,word)) == sum(len(line)-1 for line in lists)
    for j in range(n):
        num = len({flip(p)[j] for p in stable})
        assert num == 1+sum(n+flip(initial)[j] in s for s in people)
    for l,p in enumerate(stable):
        mask = sum(1<<i for i,C in enumerate(labels) if l in C)
        assert all(not (past[i] & ~mask) for i,C in enumerate(labels) if l in C)
        assert execute(initial,[e for i,e in enumerate(word) if mask>>i&1]) == p
    return len(stable),tuple(word)

def check():
    for n in range(1,4):
        perms = list(permutations(range(n)))
        profiles = best = 0
        words = {}
        for p in product(perms,repeat=2*n):
            num,word = recover(p[:n],p[n:],perms)
            if word not in words:
                words[word] = count_ideals(n,word)
            assert num <= words[word]
            best = max(best,num)
            profiles += 1
        print(n,'strict profiles',profiles,'maximum',best)
    for n in range(1,5):
        total = 0
        for word in histories(n):
            audit(n,word)
            total += 1
        print(n,'histories',total)
    for n,goal in [(8,268),(16,195472)]:
        word = [(j,j^t^(t-1)) for t in range(1,n) for j in range(n) if j < (j^t^(t-1))]
        audit(n,word)
        assert count_ideals(n,word) == goal
        print(n,'binary history',goal)
    # The two parents begin with an initial swap, meet two children,
    # and continue on disjoint paths. Each child changes once more.
    n = 16
    word = [(0,1),(0,2),(1,3)]
    for i in range(4,n,2):
        word += [(0,i),(1,i+1)]
    word += [(2,3)]
    audit(n,word)
    print('two exceptional children, asymmetric degrees, passed')

if __name__ == '__main__':
    check()
