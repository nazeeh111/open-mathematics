"""Tests of independent shift corrections and the integral move decomposition."""
from collections import Counter
from itertools import combinations, product
from random import Random
from shifts import distance


def index(n, x):
    return min(x % n, -x % n)


def twice_x(p):
    n=len(p)
    return [0]+[distance(p, s)//(1+(2*s==n)) for s in range(1, n//2+1)]


def block_choice(n, a, edges, signs):
    """The anchor orientation and the inner orientations in two copies."""
    seq=[0]+[x for pair in edges for x in pair]
    seq += [x for x in range(n) if x != a and x not in seq]+[a]
    assert len(set(seq)) == n
    p=[seq.index(x) for x in range(n)]
    q=p.copy()
    q[0],q[a]=q[a],q[0]
    for (x,y), bit in zip(edges,signs):
        t=p if bit else q
        t[x],t[y]=t[y],t[x]
    return [x+y for x,y in zip(twice_x(p),twice_x(q))]


def switches(n, rng):
    for a in [1,2,4]:
        rem=[x for x in range(1,n) if x != a]
        rng.shuffle(rem)
        edges=list(zip(rem[::2],rem[1::2]))[:4]
        base=block_choice(n,a,edges,[0]*len(edges))
        for signs in product([0,1],repeat=len(edges)):
            out=block_choice(n,a,edges,signs)
            pred=base.copy()
            for (x,y), s in zip(edges,signs):
                pred[index(n,x)]+=2*s
                pred[index(n,x-a)]-=2*s
                pred[index(n,y)]-=2*s
                pred[index(n,y-a)]+=2*s
            assert out==pred
    p=list(range(n))
    q=p.copy()
    q[1],q[2]=2,1
    e=[a-b for a,b in zip(twice_x(q),twice_x(p))]
    assert e==[0,2,-2]+[0]*(n//2-2)


def mixed(n, s, rng):
    ids=list(range(n))
    rng.shuffle(ids)
    outer=[(ids[i],ids[-1-i]) for i in range(n//9)]
    inner=[]
    blocks=[]
    for a in range(n//3, 2*n//3-2*s+1, 2*s):
        b=[(ids[k],ids[k+s]) for k in range(a,a+s)]
        blocks.append(b)
        inner.extend(b)
    assert inner
    def permute(pairs):
        u=ids.copy()
        for x,y in pairs:
            u[ids.index(x)],u[ids.index(y)]=y,x
        return [u.index(x) for x in range(n)]
    p=permute([])
    q=permute(outer+inner)
    O=[0]*n
    for x,y in outer:
        O[x],O[y]=1,-1
    counts=Counter(index(n,x-y) for b in blocks
                   for x,y in combinations([v for e in b for v in e],2))
    for _ in range(7):
        selected=[e for e in inner if rng.randrange(2)]
        a=permute(selected)
        b=permute(outer+[e for e in inner if e not in selected])
        change=[x+y-u-v for x,y,u,v in
                zip(twice_x(a),twice_x(b),twice_x(p),twice_x(q))]
        expected=Counter()
        for x,y in selected:
            for z,sign in enumerate(O):
                expected[index(n,z-x)]+=2*s*sign
                expected[index(n,z-y)]-=2*s*sign
        for d in range(1,n//2+1):
            assert abs(change[d]-expected[d])<=4*s*counts[d]
            if s==1:
                assert change[d]==expected[d]


def folded(n, vals):
    # For small orders use all distinct nonantipodal steps. Keep parallel edges.
    m=n//2
    old=vals.copy()
    M=max(map(abs,vals))
    D=(n-1)//2
    neighbors=[[] for _ in range(m+1)]
    for a in range(1,D+1):
        for x in range(1,n):
            if x==a:
                continue
            r,s=index(n,x),index(n,x-a)
            if r!=s:
                neighbors[r].append((s,a,x,1))
                neighbors[s].append((r,a,x,-1))
    caps=(3*M+D-1)//D
    assert sum(vals)==0
    results={a:Counter() for a in range(1,D+1)}
    while any(vals):
        start=next(i for i,v in enumerate(vals) if v>0)
        back={}
        queue=[start]
        for r in queue:
            if vals[r]<0:
                break
            for s,a,x,d in neighbors[r]:
                if s==start or s in back or d*results[a][x]>=caps:
                    continue
                back[s]=(r,a,x,d)
                queue.append(s)
        assert vals[r]<0
        link=[]
        u=r
        while u!=start:
            u,a,x,d=back[u]
            link.append((a,x,d))
        z=min(-vals[r],vals[start],min(caps-d*results[a][x] for a,x,d in link))
        vals[start]-=z
        vals[r]+=z
        for a,x,d in link:
            results[a][x]+=d*z
    pred=[0]*(m+1)

    def shift(a,x,z):
        pred[index(n,x)]+=z
        pred[index(n,x-a)]-=z

    for a,moves in results.items():
        x0=next(x for x in range(1,n) if x!=a and index(n,x)!=index(n,x-a))
        if sum(moves.values())%2:
            u=[0,x0,(x0-a)%n]
            u.extend(x for x in range(n) if x not in u)
            p=[u.index(x) for x in range(n)]
            q=p.copy()
            q[x0],q[x0-a]=2,1
            delta=[x-y for x,y in zip(twice_x(q),twice_x(p))]
            assert delta[index(n,x0)]==2 and delta[index(n,x0-a)]==-2
            assert sum(map(abs,delta))==4
            moves[x0]-=1
            shift(a,x0,1)
        flow=Counter()
        odd=False
        for x,value in moves.items():
            first=value//2
            if value%2:
                first+=int(odd)
                odd=not odd
            flow[x]+=first
            flow[(a-x)%n]-=value-first
        assert not odd and sum(flow.values())==0
        for x,value in flow.items():
            shift(a,x,value)
    assert old==pred


def main():
    rng=Random(131319)
    for n in range(5,54):
        switches(n,rng)
    for n in (36,41,88,91,100,109):
        for s in (1,2,4):
            mixed(n,s,rng)
    for n in range(8,50):
        for _ in range(6):
            y=[rng.randrange(-120,121) for _ in range(n//2-1)]
            folded(n,[0]+y+[-sum(y)])
    print("overlaps, signed changes, folded routing and parity checks passed")


if __name__=='__main__':
    main()
