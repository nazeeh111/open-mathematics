"""Reproduce the price ranks theorem with integer arithmetic and no solver."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random
import price_ranks as article


counts = Counter()
rng = Random(43836)


def check(yes, *detail):
    if not yes:
        raise ValueError(*detail or ("rank audit failed",))


def rank(matrix):
    """Fraction-free row elimination, reducing by the row gcd."""
    m = [list(row) for row in matrix]
    base = 0
    for col in range(len(m[0])):
        pos = next((i for i in range(base,len(m)) if m[i][col]),None)
        if pos is None:
            continue
        m[base],m[pos] = m[pos],m[base]
        p = m[base][col]
        for i in range(base+1,len(m)):
            z = m[i][col]
            if z:
                row = [p*u-z*v for u,v in zip(m[i],m[base])]
                g = max(1,gcd(*row))
                m[i] = [x//g for x in row]
        base += 1
    return base


def seed(t,h):
    """Build the five-label matrix literally, with the correction."""
    b,k = 3*t+2,6*t+8
    W = 4*b
    labels = "A"*t+"B"+"CD"*t+"CE"
    lengths = dict(A=3,B=2,C=1,D=2,E=1)
    pos,marks = 0,{}
    for char in labels:
        pos += lengths[char]
        marks[pos-1] = marks[W-pos] = char
    check(pos==2*b and len(marks)==6*t+6)
    idx = {'A':(1,0,0),'B':(0,1,0),'C':(0,0,1),'D':(1,0,-1),'E':(0,F(1,2),0)}
    M = ((6*t+4,4*t,2*t),(4*t,4*t,4*t),(2*t,4*t,0))
    check(rank(M)==3)
    q = [[0]*W for _ in range(W)]
    for x,y in product(marks,repeat=2):
        v,w = idx[marks[x]],idx[marks[y]]
        a = sum(c*d*e for c,row in zip(v,M) for d,e in zip(w,row))
        i,j = x%b,y%b
        r = 0
        if i%3==j%3==2 and max(i,j)<3*h:
            r = t*(h*int(i==j)-1)
        cost = a*h+r
        check(cost>=0 and int(cost)==cost)
        q[x][y] = int(cost)
    check(rank(q)==h+2)
    # Nonnegative row generation by B,C and h D rows. Verify all rows.
    v,w = q[b-1],q[b]
    Z = [q[b+3*i-1] for i in range(1,h+1)]
    mean = [sum(col)//h for col in zip(*Z)]
    for i,row in enumerate(q):
        label = marks.get(i)
        if label in ('A','D'):
            j = (i%b+1)//3
            check(1<=j<=t)
            d = Z[j-1] if j<=h else mean
            check(row==(d if label=='D' else [c+e for c,e in zip(d,w)]))
        elif label=='B':
            check(row==v)
        elif label=='C':
            check(row==w)
        elif label=='E':
            check([2*x for x in row]==v)
        else:
            check(not any(row))
    counts['literal seed ranks'] += 1
    return q,t*h*k


def pricecheck(t,u,h):
    b = 3*t+2
    a1,b1 = (3,b) if u==0 else (3*u+1,b*u+t+1)
    W = 4*b1
    p = article.recognize(W,W,a1,b1,1,h)
    check(p and p.rank==h+2)
    q,d = seed(t,h)
    # Dynamic-programming support, independent of the bounded maximum.
    v = [0]
    for x in range(1,W+1):
        v.append(max(v[-1],v[x-a1]+3 if x>=a1 else 0,v[x-b1]+b if x>=b1 else 0))
    if not u:
        v = list(range(W+1))
    check(v[-1]==4*b)
    prefix = [[0]*(4*b+1) for _ in range(4*b+1)]
    for x,y in product(range(4*b),repeat=2):
        prefix[x+1][y+1] = prefix[x][y+1]+prefix[x+1][y]-prefix[x][y]+q[x][y]
    def box(x,y,X,Y):
        j,k,l,m = v[x],v[y],v[X],v[Y]
        return prefix[l][m]-prefix[l][k]-prefix[j][m]+prefix[j][k]
    check(F(prefix[-1][-1],d)==p.optimum)
    for w,z in ((a1,b1),(b1,a1)):
        for x,y in product(range(1+W-w),range(1+W-z)):
            check(box(x,y,x+w,y+z)>=d,t,u,h,x,y)
            counts['literal placement prices'] += 1
    # Detect merging of nonzero rows under pullback.
    kept = [x for x in range(W) if v[x]<v[x+1]]
    matrix = [[box(x,y,x+1,y+1) for x in kept] for y in kept]
    check(rank(matrix)==h+2)
    for _ in range(30):
        x,y,X,Y = rng.choices(range(W+1),k=4)
        args = min(x,X),min(y,Y),max(x,X),max(y,Y)
        check(p.price(*args)==F(box(*args),d))
        counts['box comparisons'] += 1
    counts['literal price ranks'] += 1


def primal(t,u,g):
    b = 3*t+2
    a1,b1 = (3,b) if u==0 else (3*u+1,b*u+t+1)
    W = 4*b1*g
    p = article.recognize(W,W,g*a1,g*b1,1,t)
    s = 36*t+48
    events = Counter()
    xs,ys = set(),set()
    total = F(0)
    for i in range(p.occurrences):
        (x,y,w,h),cost = p.occurrence(i)
        check((w,h) in ((a1*g,b1*g),(b1*g,a1*g)) and 0<=x<=W-w and 0<=y<=W-h)
        check(cost>0 and int(s*cost)==s*cost)
        v = int(cost*s)
        events[x,y] += v
        events[x+w,y] -= v
        events[x,y+h] -= v
        events[x+w,y+h] += v
        xs.update((x,x+w))
        ys.update((y,y+h))
        total += cost
        check(p.price(x,y,x+w,y+h)==1)
        counts['expanded fractional occurrences'] += 1
    check(total==p.optimum)
    loads = Counter()
    for x in sorted(xs):
        z = 0
        for y in sorted(ys):
            loads[y] += events[x,y]
            z += loads[y]
            check(0<=z<=s,t,u,x,y,z)
            counts['load comparisons'] += 1
    if u==0 and g==1:
        # Compare the whole shortfall matrix directly, one cell per block.
        tags = ['A']*t+['B','C1']+['D','C']*(t-1)+['D','CL','E']
        labels = []
        for ch in tags:
            labels.extend([ch]*{'A':3,'B':2,'D':2}.get(ch,1))
        labels += labels[::-1]
        check(len(labels)==W)
        C = {'C1':4,'C':1,'CL':2}
        for x,y in product(range(W),repeat=2):
            L,K = labels[x],labels[y]
            slack = (C.get(L,0)*C.get(K,0))//2
            slack += int(('D' in (L,K)) and ('B' in (L,K) or 'E' in (L,K)))
            check(s-sum(v for (i,j),v in events.items() if i<=x and j<=y)==slack,t,L,K)
            counts['shortfalls'] += 1
    tiles = [p.whole(i) for i in range(p.target)]
    for i,(x,y,w,h) in enumerate(tiles):
        check((w,h) in ((a1*g,b1*g),(b1*g,a1*g)) and 0<=x<=W-w and 0<=y<=W-h)
        check(all(X+U<=x or x+w<=X or Y+V<=y or y+h<=Y for X,Y,U,V in tiles[:i]))
        counts['ordinary tiles'] += 1


def original(t,u,g,h,swap,large):
    b = 3*t+2
    a1,b1 = (3,b) if u==0 else (3*u+1,b*u+t+1)
    W = 4*g*b1
    check(gcd(a1,b1)==1)
    args = (W,W)+( (g*b1,g*a1) if swap else (g*a1,g*b1) )
    n = 16*t+10
    for r in (1,n,n+1,2*n):
        data = args+(r,)
        p = article.recognize(*data,h)
        check(p and p.t==t and p.a==g*a1 and p.b==g*b1 and p.rank==h+2)
        check(article.verify(*data,p) and article.decide(*data)==(r<=n))
        bits = article.encode(*data,p)
        check(len(bits)==2*max(data).bit_length() and article.read(*data,bits)==p)
        for bad in (bits[:-1],bits+'0','1'+'0'*len(bits),None,True,bits[:-1]+'x'):
            check(article.read(*data,bad) is None)
            counts['malformed encodings'] += 1
        for z in (p._replace(h=0),p._replace(width=True),p._replace(a=True),
                  tuple.__new__(article.Plan,()),tuple.__new__(article.Plan,(*p,False))):
            check(article.verify(*data,z) is False)
            counts['malformed plans'] += 1
        counts['decisions'] += 1
    for i in {0,4*t+1,4*t+2,4*t+b+1,4*t+b+2,n-1}:
        x,y,w,k = p.whole(i)
        check((w,k) in (args[2:],args[2:][::-1]) and 0<=x<=W-w and 0<=y<=W-k)
    for i in {0,p.occurrences-1,p.occurrences//2,32*t-1,32*t,32*(t+1),rng.randrange(p.occurrences)}:
        (x,y,w,k),weight = p.occurrence(i)
        check(weight>0 and (w,k) in (args[2:],args[2:][::-1]))
        check(0<=x<=W-w and 0<=y<=W-k and p.price(x,y,x+w,y+k)==1)
        counts['large indexed queries' if large else 'indexed queries'] += 1
    counts['maximum bits'] = max(counts['maximum bits'],W.bit_length())
    counts['maximum rank bits'] = max(counts['maximum rank bits'],p.rank.bit_length())


def main():
    for t in range(1,9):
        for h in range(1,t+1):
            for u in (0,2):
                pricecheck(t,u,h)
                original(t,u,t+1,h,t%2,False)
        for u,g in ((0,1),(2,1),(3,5)):
            primal(t,u,g)
    for j in (12,54,137,515,2049,4097):
        t = 2**j
        for u in (0,t,t+1):
            for h in (1,t//2,t):
                original(t,u,t+3,h,j%2,True)
    for args in ((20,21,3,5,26),(21,21,3,5,27),(20,20,4,5,26),(20,20,3,3,26)):
        check(article.decide(*args) is None)
    print('All checks passed')
    for k,v in sorted(counts.items()):
        print(k,v)


if __name__ == '__main__':
    main()
