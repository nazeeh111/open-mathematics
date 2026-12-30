"""Independent direct access, placement distances and rank tests."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product,combinations_with_replacement,permutations
import price_ranks
import price_ideals

stats = Counter()


def check(ok,*args):
    if not ok:
        raise ArithmeticError(*args)


def strict(t,u):
    a,b = 3*u+1,3*t+2
    d = b*u+t+1
    L = 4*d
    args = L,L,a,d,16*t+10
    plan = price_ranks.recognize(*args)
    check(price_ranks.verify(*args,plan),t,u)
    alpha = 1+Q(4,6*t+8)
    beta = Q(2*t+4,6*t+8)
    check(beta>Q(1,3) and beta*(1-Q(1,t))<Q(1,3))
    def terms(c,w):
        # Count occurrences at the indicated seed residues directly.
        lo,hi = plan._project(c),plan._project(c+w)
        people = []
        for i in range(1,t+1):
            count = sum(lo<=j*b+3*i-1<hi for j in range(4))
            if w==d:
                count -= 1
            check(count in (0,1),lo,hi,w,i,count)
            if count:
                people.append(i)
        check(len(people)<=1,t,u,c,w,people)
        stats['candidate starts'] += 1
        return tuple(people)
    short = {terms(x,a) for x in range(L-a+1)}
    long = {terms(x,d) for x in range(L-d+1)}
    stats['physical queries by support'] += 2*(L-a+1)*(L-d+1)
    for i,j in product(range(1,t+1),repeat=2):
        x,y = (b+i)*a-d,(j-1)*a
        check(terms(x,d)==(i,) and terms(y,a)==(j,),i,j)
        s0 = plan.price(x,y,x+d,y+a)
        check(s0==alpha+beta/t,t,u,i,j,s0,alpha+beta/t)
        di = s0+beta*(int(i==j)-Q(1,t))
        check(di==alpha+beta*int(i==j))
        stats['constant recovery entries'] += 1
    if t==4:
        check(alpha*32==36 and (alpha+beta)*32==48)
        check((alpha+beta/t)*32==39 and (alpha+beta/2)*32==42)
    for mode in ('rank','scale'):
        for eps in (Q(0),Q(1,12),Q(1,6),beta/2,Q(1,4),Q(1,3),beta,Q(3,4)):
            gamma = max(0,1-eps/beta)
            k = min(t,1//gamma) if gamma else t
            rank = 2+(t+k-1)//k
            maxerr = 0
            for w,h in product(short,long):
                if not w or not h:
                    if mode=='scale':
                        maxerr = max(maxerr,beta*(Q(1,2)-Q(1,t)))
                    continue
                i,j = w[0]-1,h[0]-1
                if mode=='rank':
                    step = min(k,t-(i//k)*k)
                    Tij = Q(int((i//k)==(j//k)),step)
                    err = beta*abs(Tij-int(i==j))
                else:
                    err = beta*abs(Q(1,2)-int(i==j))
                maxerr = max(maxerr,err)
            if mode=='rank':
                check(maxerr<=eps and rank>=t*(beta+alpha-1-eps)/5-1,t,u,k,eps,maxerr)
            else:
                check(maxerr==beta/2)
            if mode=='rank':
                check(rank>=t*max(0,Q(1,3)-eps)/5-1)
                check(rank<=6+12*t*max(0,Q(1,3)-eps))
                if maxerr<beta/2:
                    check(rank>=(t-1)*(beta-2*maxerr)/(2*alpha+beta+2*maxerr))
            stats['approximation laws'] += 1


def ideals():
    for x,y,z in permutations((2,3,4)):
        rows = tuple(combinations_with_replacement(range(z,-1,-1),y))
        seen = set()
        for H in product(rows,repeat=x):
            if any(a<b for i in range(1,x) for a,b in zip(H[i-1],H[i])):
                continue
            buf = price_ideals.encode((x,y,z),lambda i,j:H[i][j])
            check(buf not in seen)
            seen.add(buf)
            for i,j in product(range(x),range(y)):
                check(price_ideals.query((x,y,z),buf,i,j)==H[i][j])
                stats['indexed heights'] += 1
        check(len(seen)==490,x,y,z,len(seen))
        stats['unique valid buffers by layout'] += len(seen)


def blocks():
    # Each matrix is stored before division by a common denominator q.
    for t,n in ((2,1),(3,1),(4,1),(4,2),(5,4),(6,2),(6,3)):
        h = t//2
        if n<h:
            blocks,w,q = n,t//n,n
            choices = list(permutations(range(w)))
        else:
            blocks,w,m = h,2,n//h
            q = h*m
            choices = list(range(m+1))
        seen = set()
        for code in product(choices,repeat=blocks**2):
            a = [[0]*t for _ in range(t)]
            for l,c in enumerate(code):
                i,j = divmod(l,blocks)
                if n<h:
                    for x,z in enumerate(c):
                        a[i*w+x][j*w+z] = 1
                else:
                    a[2*i][2*j] = a[2*i+1][2*j+1] = c
                    a[2*i+1][2*j] = a[2*i][2*j+1] = m-c
            for i in range(blocks*w,t):
                a[i][i] = q
            check(q<=n and min(map(min,a))>=0)
            check(all(sum(r)==q for r in a) and all(sum(r)==q for r in zip(*a)))
            seen.add(tuple(map(tuple,a)))
        check(len(seen)==len(choices)**(blocks**2))
        stats['separated stochastic matrices'] += len(seen)


if __name__=='__main__':
    blocks()
    ideals()
    for t in (2,3,4,7,15):
        for u in (2,7,8*t,16*t):
            strict(t,u)
    print('Independent direct-access, isometry and robust rank checks passed')
    for k,v in sorted(stats.items()):
        print(k,v)
