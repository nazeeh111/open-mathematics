"""Exact finite checks for the fixed-total price theorem. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

import fixed_totals as reader
import price_ranks as base

counts = Counter()
rng = Random(70431)


def rankmod(M, p=1009):
    """Exact rank modulo p, hence a lower bound over the rationals."""
    basis = {}
    for row in M:
        a = [int(v.numerator)*pow(int(v.denominator),-1,p)%p for v in row]
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in basis:
                c = pow(a[i],-1,p)
                basis[i] = [x*c%p for x in a]
                break
            a = [(x-a[i]*y)%p for x,y in zip(a,basis[i])]
    return len(basis)


def directions(k):
    rotations = [(0,1)]
    for j in range(1,k):
        u = F(1,4**j)
        rotations.append(((1-u*u)/(1+u*u),2*u/(1+u*u)))
    pts = []
    for signs in product((-1,1),repeat=k):
        x,y = 1,0
        for sign,(c,s) in zip(signs,rotations):
            x,y = c*x-sign*s*y,c*y+sign*s*x
        assert x*x+y*y==1
        pts.append((x,y))
    assert len(set(pts))==1<<k
    assert all(sum(col)==0 for col in zip(*pts))
    # Nonnegative products obtained by the folds, checked entry by entry.
    folded = pts
    features = []
    for c,s in rotations:
        features.append([(max(y,0),max(-y,0)) for _,y in folded])
        folded = [(c*x+s*abs(y),-s*x+c*abs(y)) for x,y in folded]
    assert set(folded)=={(1,0)}
    result = []
    for i,(x,y) in enumerate(pts):
        row = []
        for j,(v,w) in enumerate(pts):
            cost = 1-x*v-y*w
            assert (cost==0)==(i==j)
            assert cost==2*sum(L[i][0]*L[j][1]+L[i][1]*L[j][0] for L in features)
            row.append(F(cost,len(pts)))
            counts['fold identities'] += 1
        result.append(row)
    return result


def subset_matrix(k):
    m = 1 << (k-1)
    q = k*k
    T = []
    for i in range(2*m):
        row = []
        for j in range(2*m):
            entry = (1-((i%m)&(j%m)).bit_count())**2
            row.append(F(entry if i//m==j//m else q-entry,m*q))
        T.append(row)
    return T


def rectangles():
    # For each row family use all columns compatible with that family.
    for r in range(4):
        m = 1 << r
        largest = 0
        for mask in range(1 << m):
            A = [i for i in range(m) if (mask >> i) & 1]
            allowed = [j for j in range(m) if all((i&j).bit_count()!=1 for i in A)]
            n = sum((i&j)==0 for i in A for j in allowed)
            largest = max(largest,n)
            counts['maximal column tests'] += 1
        assert largest==m


def parameters(t,u=0,g=1,swap=False):
    b = 3*t+2
    a1,b1 = (3,b) if not u else (3*u+1,b*u+t+1)
    sides = (g*b1,g*a1) if swap else (g*a1,g*b1)
    return (4*g*b1,4*g*b1,*sides,16*t+10)


def prefix(M):
    P = [[0]*(len(M)+1)]
    for row in M:
        acc = 0
        z = [0]
        for j,x in enumerate(row):
            acc += x
            z.append(P[-1][j+1]+acc)
        P.append(z)
    return P


def block(P,x,y,w,h):
    return P[x+w][y+h]+P[x][y]-P[x+w][y]-P[x][y+h]


def compare(t,T,p):
    assert all(min(row)>=0 and sum(row)==1 for X in (T,zip(*T)) for row in X)
    b, s = 3*t+2,6*t+8
    W = 4*b
    c = 2+F(4,t)
    P = prefix(T)
    assert rankmod(T)+2==p.rank
    for i,j in product(range(t+1),repeat=2):
        assert p.prefix(i,j)==P[i][j]
        counts['stochastic prefixes'] += 1
    if t>8:
        return
    # Build the changed matrix literally, independently of prefix summation.
    M = [[p.board.price(x,y,x+1,y+1) for y in range(W)] for x in range(W)]
    before = prefix(M)
    for i,j in product(range(t), repeat=2):
        for x in range(3*i+2,W,b):
            for y in range(3*j+2,W,b):
                M[x][y] += c*(t*T[i][j]-1)/s
    assert min(map(min,M))>=0
    assert rankmod(M)==p.rank
    after = prefix(M)
    assert after[W][W]==before[W][W]==p.board.optimum
    for w,h in ((3,b),(b,3)):
        for x,y in product(range(W-w+1),range(W-h+1)):
            assert block(after,x,y,w,h)==block(before,x,y,w,h)>=1
            counts['unchanged placement sums'] += 1
    for _ in range(75):
        x,X = sorted(rng.choices(range(W+1),k=2))
        y,Y = sorted(rng.choices(range(W+1),k=2))
        assert p.price(x,y,X,Y)==block(after,x,y,X-x,Y-y)
        counts['seed box sums'] += 1
    for u,g in ((2,1),(3,2)):
        args = parameters(t,u,g,True)
        q = reader.choose(*args,p.style)
        wall,a1,b1 = args[0],args[3],args[2]
        # Project by all original fitting sums on this small square.
        pairs = [(a1*i+b1*j,3*i+b*j) for j in range(5)
                 for i in range((wall-b1*j)//a1+1)]
        image = [max(z for v,z in pairs if v<=x) for x in range(wall+1)]
        kept = [i for i in range(wall) if image[i+1]>image[i]]
        compressed = [[block(after,image[x],image[y],image[x+1]-image[x],
                              image[y+1]-image[y]) for y in kept] for x in kept]
        assert rankmod(compressed)==p.rank
        counts['transferred ranks'] += 1
        for _ in range(40):
            x,X = sorted(rng.choices(range(wall+1),k=2))
            y,Y = sorted(rng.choices(range(wall+1),k=2))
            assert q.price(x,y,X,Y)==block(after,image[x],image[y],
                                          image[X]-image[x],image[Y]-image[y])
            counts['changed box sums'] += 1


def large(k):
    t = 1 << k
    for style in ('circle','subsets'):
        for u,g in ((0,1),(t,3)):
            A,B,x,y,n = args = parameters(t,u,g,True)
            p = reader.choose(*args,style)
            assert reader.verify(*args,p)
            bits = reader.encode(*args,p)
            assert len(bits)==1+2*max(args).bit_length()
            assert reader.read(*args,bits)==p
            assert base.decide(*args) and not base.decide(A,B,x,y,n+1)
            assert p.price(0,0,A,B)==p.board.optimum
            for invalid in (None,0,bits+'0',bits[1:],'2'+bits[1:],bits[:-1]+'x'):
                assert reader.read(*args,invalid) is None
                counts['bad encodings'] += 1
            wrong = p._replace(board=p.board._replace(t=t-1))
            for invalid in ((),None,p._replace(style=''),wrong,
                            tuple.__new__(reader.Price,()),tuple.__new__(reader.Price,(*p,0))):
                assert not reader.verify(*args,invalid)
                counts['bad records'] += 1
            for i in (0,1,p.board.occurrences-1,rng.randrange(p.board.occurrences)):
                (x0,y0,w,h),weight = p.board.occurrence(i)
                assert weight>0 and p.price(x0,y0,x0+w,y0+h)==1
                counts['indexed prices'] += 1
            for w,h in ((x,y),(y,x)):
                i,j = rng.randrange(A-w+1),rng.randrange(B-h+1)
                assert p.price(i,j,i+w,j+h)>=1
                counts['placement queries'] += 1
            assert p.prefix(t,t//3)==t//3
            counts['max field bits'] = max(counts['max field bits'],A.bit_length())


def main():
    rectangles()
    for k in range(2,6):
        for style,T in (('circle',directions(k)),('subsets',subset_matrix(k))):
            t = 1 << k
            compare(t,T,reader.choose(*parameters(t),style))
    for k in (2,5,37,128):
        large(k)
    for t in (1,2,3,5,11):
        assert reader.choose(*parameters(t),'circle') is None
    print('Fixed totals and rank tests passed')
    for name,value in sorted(counts.items()):
        print(name,value)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
