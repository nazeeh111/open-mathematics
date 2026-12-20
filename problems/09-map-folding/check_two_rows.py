"""Finite controls for the Morgan translation. No DP-to-grid assertion."""
from collections import Counter
from itertools import permutations, product, combinations

def words(n):
    return product((0,1),repeat=n)

def census(n):
    count=Counter()
    for rank in permutations(range(2*n)):
        pages=[[],[],[]]
        bits=[]
        for i,a in enumerate(rank):
            r,c=divmod(i,n)
            for j,p in [(i+1,c%2)]*(c+1<n)+[(i+n,2)]*(r==0):
                b=rank[j]
                bits.append(int((a>b)^((r+c)%2)))
                pages[p].append(tuple(sorted((a,b))))
        if any(a<c<b<d or c<a<d<b for page in pages for (a,b),(c,d) in combinations(page,2)):
            continue
        for i in range(n-1):
            a,b,c,d=rank[i],rank[n+i],rank[i+1],rank[n+i+1]
            x,y,z,t=a<b,c<d,a<c,b<d
            assert ((x!=y and z==t and (max(a,b)<min(c,d) if z else max(c,d)<min(a,b))) or
                    (x==y and z!=t and (min(a,b)<min(c,d)<max(c,d)<max(a,b) if z==x else
                                       min(c,d)<min(a,b)<max(a,b)<max(c,d))))
        count[''.join(map(str,bits))]+=1
    return count

def diff(b):
    return 2*sum(b)-len(b)

def placements(a,b,l,r):
    for pos in combinations(range(len(b)),len(a)):
        start=0
        bal=l
        for x,i in zip(a,pos):
            if b[i]!=x or bal+diff(b[start:i])!=0:
                break
            bal=0
            start=i+1
        else:
            if bal+diff(b[start:])==r:
                return True
    return False

def scan(a,b,l,r):
    i=0
    for x in b:
        if not l and i<len(a) and a[i]==x:
            i+=1
        else:
            l+=2*x-1
    return i==len(a) and l==r

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for n in range(1,5):
        c=census(n)
        print(n,len(c),sum(c.values()),flush=True)
        if n==2:
            assert c['1000']==1 and not c['0000']
    cases=0
    for m in range(5):
        for n in range(6):
            for a,b,l,r in product(words(m),words(n),range(-2,3),range(-2,3)):
                assert placements(a,b,l,r)==scan(a,b,l,r),(a,b,l,r)
                cases+=1
    print(cases,'ray comparisons')

def orders(n):
    # Signed column numbers encode the top and bottom cells.
    if not n:
        yield ()
        return
    def crosses(rank,i,j,k,l):
        a,b=sorted((rank[i],rank[j]))
        return (a<rank[k]<b)!=(a<rank[l]<b)
    for prev in orders(n-1):
        for i,j in combinations(range(2*n),2):
            for x in [n,-n]:
                order=list(prev)
                order.insert(i,x)
                order.insert(j,-x)
                rank={v:k for k,v in enumerate(order)}
                if any(crosses(rank,n,-n,t,-t) for t in range(1,n)):
                    continue
                if n>1 and (crosses(rank,n,n-1,-n,1-n) or
                    any(crosses(rank,h*n,h*(n-1),s*t,s*(t-1))
                        for t in range(n-2,1,-2) for s in (1,-1) for h in (1,-1))):
                    continue
                yield order

def bitword(order,n):
    positions={v:k for k,v in enumerate(order)}
    bits=[]
    for r,s in enumerate([1,-1]):
        for i in range(1,n+1):
            targets=[s*(i+1)]*(i<n)+[-i]*(r==0)
            for v in targets:
                bits.append(str(int((positions[s*i]>positions[v])^((i-1+r)%2))))
    return ''.join(bits)

def local(n):
    for start in '01':
        for top in words(n-1):
            for low in words(n-1):
                seam=int(start)
                s=''
                for x,y in zip(top,low):
                    s+=str(x)+str(seam)
                    seam^=1^x^y
                yield s+str(seam)+''.join(map(str,low))

if __name__=='__main__':
    for n in range(1,7):
        c=Counter(bitword(o,n) for o in orders(n))
        if n<5:
            assert c==census(n)
        missing=set(local(n))-c.keys()
        assert len(c)+len(missing)==2*4**(n-1)
        print('width, foldable, orders, local failures',n,len(c),sum(c.values()),sorted(missing)[:5],len(missing),flush=True)
        if n==5:
            def compass(bits):
                letters=[]
                for i in range(4):
                    vertex=bits[2*i]+bits[min(2*i+3,8)]+bits[9+i]+bits[2*i+1]
                    assert vertex.count('1') in (1,3)
                    minority='1' if vertex.count('1')==1 else '0'
                    letters.append('NESW'[vertex.index(minority)])
                return ''.join(letters)
            masks={compass(w):w for w in local(n) if w[1]=='1'}
            assert len(masks)==256
            rejected=sorted(word for word,w in masks.items() if not c[w])
            assert rejected==['NEWN','NEWS','SEWN','SEWS']
            enws=masks['ENWS']
            assert enws=='1110101111010' and c[enws]==1
            assert bitword([4,-1,-2,2,1,3,-3,-4,-5,5],5)==enws
            print('ENWS folds. Width-five exclusions',rejected,flush=True)
