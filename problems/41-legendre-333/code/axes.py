"""Different order actions. Generate the 112 restricted inputs independently."""
from collections import Counter
from functools import cache
from itertools import permutations,product

from classified import blocks,decode
from lift import demand
from phases import E,nums


@cache
def triples(total,center,modulus):
    out=[]
    for a,b in product(range(-21,22,2),repeat=2):
        z=(a,b,total-a-b)
        if abs(z[2])>21:continue
        if not modulus:
            if len(set(z))>1:continue
        else:
            v=[1 if t%modulus==1 else -1 if t%modulus==modulus-1 else 8 for t in z]
            if 8 in v or sum(v)!=center:continue
        n=sum(t*t for t in z)
        if n<=579:out.append((n,z))
    return sorted(out)


def nine(totals,centers,moduli):
    p,q,r=[triples(*z)for z in zip(totals,centers,moduli)]
    for h,a in p:
        for j,b in q:
            for k,c in r:
                if h+j+k>585:break
                v=sum(zip(a,b,c),())
                yield v,(h+j+k,)+tuple(sum(x*y for x,y in zip(v,v[d:]+v[:d]))for d in range(1,5))


def expected():
    p=[((-11,7,17),(-7,1,1)),((-1,1,13),(-11,-7,13))]
    out=set()
    for s,t in p:
        for x,y in product(permutations(s),permutations(t)):
            a=sum(((i,-5,1) for i in x),())
            b=sum(((i,1,1) for i in y),())
            out.add((a,b))
    demand(len(out)==54)
    return out


def profiles():
    table={}
    for x,k in nine((13,-15,3),(1,-3,3),(4,4,4)):
        table.setdefault(k,[]).append(x)
    demand(sum(map(len,table.values()))==70035)
    want=expected()
    for graph,c in product((False,True),(-3,3)):
        out=set()
        m=0 if graph else 6
        for y,(e,*z) in nine((-5,3,3),(1,c,c),(6,m,m)):
            key=(594-e,)+tuple(-74-u for u in z)
            out.update((x,y)for x in table.get(key,[]))
        demand(out==(want if graph or c==3 else set()))
    print('mixed 9 profiles, 0 or 54: all shapes agree')


def jobs():
    pairs=(E/'graph6-input.txt').read_text().splitlines()
    demand(len(pairs)==22)
    for i,s in enumerate(pairs):
        a,b=(decode(z) for z in s.split())
        demand(a[::37]==[1,-3,3] and b[::37] in ([1,-3,-3],[1,3,3]))
        if b[37]==3:
            for u in range(4):yield i,0,u
        for g,p in product((1,2),(0,1)):
            yield i,g,p


def verify():
    profiles()
    rows=blocks('axes-search.txt')
    demand(len(rows)==len(list(jobs()))==112)
    tally=[Counter()for h in range(3)]
    for (i,g,p),s in zip(jobs(),rows):
        size,v,r=s.splitlines()
        x,y,z,m,h=nums(size,'size')
        j,n,f,k,l,t,u=nums(v,'totals')
        ranks=nums(r,'ranks')
        demand((i,g,p)==(x,y,z) and j==i)
        demand(h<=18 and m<=16 and len(ranks)==m+1 and sum(ranks)==f)
        demand(n<=3**h and 3*n>=3**h-1 and k<=f<=n and u<=t<=l and k<=l and u==0)
        tally[g].update(dict(enumerate((n,f,k,l,t,u))))
    for j,d in enumerate(tally):
        print('mixed axes',j,*[d[i]for i in range(6)])


def replay(cache):
    for (i,g,p),s in zip(jobs(),blocks('axes-search.txt')):
        cache.job(f'axes-{i}-{g}-{p}',[cache.compile('mixed_axes'),i,g,p],
                  stdin=E/'graph6-input.txt',out=s.encode())


if __name__=='__main__':
    verify()
