"""Small independent checks for the ranks and the four-choice bound."""
from itertools import combinations,permutations
from math import gcd
from lift import demand

FOUR={(2,4),(2,20),(18,36),(34,36)}


def allowed(a,b,c,d):
    demand(len({a%37,b%37,c%37,d%37})==4)
    k=pow(b-a,-1,37)
    return tuple(sorted(((c-a)*k%37,(d-a)*k%37))) in FOUR


def verify():
    for d,f in ((3,1),(9,3),(37,18),(111,36),(333,36)):
        demand(next(k for k in range(1,37)if pow(167,k,d) in (1,d-1))==f)
    for d,n in ((111,2),(333,6)):
        demand(next(k for k in range(1,37)if pow(167,k,d)==1)==36)
        demand(sum(gcd(j,d)==1 for j in range(d))==n*36)
    H={e*pow(167,i,333)%333 for i in range(36)for e in (1,-1)}
    demand(len(H)==72 and not H.intersection((121,211)))
    demand(334**108<167**144)
    choices=sorted((a,b,c)for a,b in combinations(set(range(37))-{1,36},2)
                   for c in range(37) if c not in (a,b,1,36)
                   and allowed(a,b,c,1) and allowed(a,b,c,36))
    demand(choices==[(6,20,29),(17,31,8)])
    for a,b,c in choices:
        demand(len({s*t%37 for s in (1,-1) for t in (1,a,b,c)})==8)
    for (i,j),(u,v) in combinations(FOUR,2):
        if len({i,j,u,v})==4:
            demand(not allowed(i,j,u,v))
    tested=0
    for q,r in FOUR:
        demand(not allowed(0,q,1,r) and not allowed(0,r,1,q))
        for c,e in ((q,r),(r,q)):
            for a,b in permutations(set(range(37))-{0,1,c,e},2):
                tested+=1
                demand(not (allowed(0,b,c,a) and allowed(e,b,1,a)))
    demand(tested==8448)
    triples=[(a,b,c)for a in range(5)for b in range(a,5)for c in range(b,5)
             if {a+b,b+c,c+a}<={2,4}]
    demand(triples==[(0,2,2),(1,1,1),(1,1,3),(2,2,2)])
    print('Characteristic 167 orders and four-choice switch tests checked.')


if __name__=='__main__':
    verify()
