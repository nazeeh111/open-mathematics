"""Independent exact checks for the weighted-column and projected count argument."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod
from functools import lru_cache

F=range(5)
BINARY=tuple((1,t) for t in F)+((0,1),)
POINTS=tuple((1,i,j) for i,j in product(F,repeat=2))+tuple((0,*p) for p in BINARY)

def dot(x,y):
    return sum(i*j for i,j in zip(x,y))%5

def times(poly,L):
    out=Counter()
    for mons,value in poly.items():
        for i,a in enumerate(L):
            if a and mons[i]<4:
                t=mons[:i]+(mons[i]+1,)+mons[i+1:]
                out[t]+=value*a
    return {u:v%5 for u,v in out.items() if v%5}

def coefficient(cols,b):
    poly={(0,)*b:1}
    for L in cols: poly=times(poly,L)
    return poly.get((4,)*b,0)

def plane_checks():
    rec=Counter()
    for dist in product(range(4),repeat=6):
        m=sum(dist)
        if m not in (8,9): continue
        cols=[col for col,e in zip(BINARY,dist) for _ in range(e)]
        d=sum(e>0 for e in dist)
        if m==8:
            const=coefficient(cols,2)
            assert const==(-sum(prod(dot(col,p) for col in cols) for p in BINARY))%5
            if not const: rec['eight vanish',d]+=1
            continue
        good=[coefficient(cols[:k]+cols[k+1:],2) for k in range(9)]
        assert any(good)
        rec['nine',d]+=1
        if d==3: assert all(good)
        if d>=5:
            assert any(good[i] and len(set(cols[:i]+cols[i+1:]))==5 for i in range(9))
        if d==4:
            repeated=[col for col in set(cols) if cols.count(col)>1]
            assert len(repeated)>=2
            assert all(good[cols.index(a)] or good[cols.index(b)] for a,b in combinations(repeated,2))
    print('Binary directions, line multiplicities 0..3',sorted(rec.items()))
    boundary=[(1,0)]*3+[(0,1)]*3+[(1,1),(1,4)]
    assert coefficient(boundary,2)==0
    print('Eight-column boundary coefficient',coefficient(boundary,2))

def small_repairs():
    # All small allowed-set grids of these exact sizes. These columns
    # have kernels carried by pairwise nonparallel coordinate restrictions.
    for cols,exp in [([(1,),(1,),(4,)],(2,1,1)),(list(BINARY[:4]),(2,2,2,2))]:
        rank=len(cols[0])
        assert coefficient([col for col,e in zip(cols,exp) for _ in range(e)],rank)
        grids=0
        outcomes=Counter()
        for sets in product(*(tuple(combinations(F,e+1)) for e in exp)):
            colsum=Counter(tuple(dot(z,row) for row in zip(*cols)) for z in product(*sets))
            assert len(colsum)==5**rank
            outcomes[min(colsum.values())]+=1
            grids+=1
        print('Repairs',rank,grids,'grids',grids*5**rank,'targets',sorted(outcomes.items()))

def counts(columns,sets):
    start=(0,)*len(columns[0])
    freq={start:1}
    for v,S in zip(columns,sets):
        nxt=Counter()
        for x,count in freq.items():
            for t in S:
                nxt[tuple((i+j*t)%5 for i,j in zip(x,v))]+=count
        freq=nxt
    return freq

def three_space():
    assert max(sum(comb(e,2) for e in x) for x in product(range(4),repeat=6) if sum(x)==8)==7
    assert comb(19,2)//(comb(8,2)-7)==8
    assert 8*comb(11,4)<comb(19,4)
    # Exactly eight weighted columns in one plane. No eighth-degree
    # all-fours product there. Eleven more columns off that plane.
    cols=[(1,0,0),(0,1,0),(1,1,0),(1,4,0)]
    cols.extend((x,(x*x+shift)%5,1) for x in F for shift in [0,1])
    cols.append((0,2,1))
    ws=[3,3]+[1]*(len(cols)-2)
    tokens=[(i,L) for i,(L,w) in enumerate(zip(cols,ws)) for _ in range(w)]
    assert len(tokens)==19 and len(set(cols))==len(cols)
    perplane=[{j for j,(_,v) in enumerate(tokens) if dot(v,p)==0} for p in POINTS]
    heavy=[P for P in perplane if len(P)==8]
    assert len(heavy)==1 and max(map(len,perplane))==8
    print('Nineteen-copy example, plane loads',sorted(Counter(map(len,perplane)).items()))
    hits=[]
    for S in combinations(range(19),4):
        if all(not P.isdisjoint(S) for P in heavy): hits.append(S)
    assert len(hits)==comb(19,4)-comb(11,4)
    # Extend initial choices by the first multiplier that keeps the product nonzero.
    # Each chosen multiset provides the powers to use in a grid-certificate check.
    print('Hitting subsets',len(hits),'of',comb(19,4))
    for S in (hits[0],hits[len(hits)//2],hits[-1]):
        used=list(S)
        poly={(0,0,0):1}
        for j in used: poly=times(poly,tokens[j][1])
        while len(used)<12:
            free=[j for j in range(19) if j not in used]
            assert all(not set(free)<=P for P in perplane)
            for j in free:
                trial=times(poly,tokens[j][1])
                if trial:
                    used.append(j)
                    poly=trial
                    break
            else: raise AssertionError('stalled')
        assert set(poly)=={(4,4,4)}
        s=Counter(tokens[j][0] for j in used)
        I=sorted(s)
        assert all(0<s[i]<=ws[i] for i in I)
        # Allow w_i+1 values for the selected coordinates, retaining
        # all other coordinates unchanged. Check all 125 totals.
        product_sets=[[(t+i)%5 for t in range(ws[i]+1)] for i in I]
        freq=counts([cols[i] for i in I],product_sets)
        assert len(freq)==125 and min(freq.values())>0
        print('Start',S,'coefficient',poly[4,4,4],'fewest repairs over 125 totals',min(freq.values()))

@lru_cache(None)
def size(n,D):
    if D<0: return 0
    if n==0: return 1
    if D>=3*n: return 4**n
    return sum(size(n-1,D-i) for i in range(4))

def lex_tuple(n,D,k):
    # k starts at 1. No closed-form indices used by this unranker.
    out=[]
    for j in reversed(range(n)):
        for i in (3,2,1,0):
            L=size(j,D-i)
            if k>L:
                k-=L
            else:
                out.append(i)
                D-=i
                break
        else: raise ValueError("tuple index too large")
    assert k==1
    bound=4**n-sum(i*4**j for j,i in enumerate(reversed(out)))
    return tuple(out),bound

def tuples():
    assert lex_tuple(5,7,5)==((3,2,2,0,0),96)
    assert lex_tuple(3,4,4)==((2,2,0),24)
    for h in range(2,65):
        n=3*h+1
        a,b=lex_tuple(n,n+2,2*h+3)
        assert a==(3,)*h+(1,2)+(0,)*(2*h-1) and 2*b==5*16**h
        c,d=lex_tuple(n+1,n+3,2*h+4)
        assert c==(3,)*h+(2,1,1)+(0,)*(2*h-1) and 4*d==27*16**h
        if h<=4: print('h',h,'BD bounds',b,d)
    print('Grid tuples verified h = 2..64 with n = 3 and 5 endpoints')


if __name__ == "__main__":
    plane_checks()
    small_repairs()
    three_space()
    tuples()
