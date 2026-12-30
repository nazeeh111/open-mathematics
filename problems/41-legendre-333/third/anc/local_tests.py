"""Small congruences and degree factors in the character tests."""
from math import gcd

if not __debug__:raise RuntimeError("Enable assertions.")


def primary():
    def mul(a,b):
        return [sum(x*b[i-j] for j,x in enumerate(a))%1369 for i in range(37)]

    def power(a,k):
        ans=[1]+[0]*36
        for d in bin(k)[2:]:
            ans=mul(ans,ans)
            if d=='1':ans=mul(ans,a)
        return ans

    e=[1]+[0]*36
    for i in range(1,37):
        e=mul(e,power([1]*i+[0]*(37-i),pow(i,4,37)))
    a=power(e,36)
    a[0]-=1
    t=[v-a[-1] for v in a]
    assert all(v%37==0 for v in t) and sum(t)%1369==0
    assert (6+21*5)%37==0


def secondary():
    j={pow(2,k,37):k for k in range(36)}
    assert len(j)==36 and j[10]==24 and j[26]==12
    for s in (15,17):
        total=sum(r*(1 if r%3==1 else -1)*pow(s,j[r%37],19)
                  for r in range(1,111) if gcd(r,111)==1)
        assert total%19==0 and pow(s,18,19)==1
    assert pow(19,12,111)==10
    for p,g in ((37,pow(2,31,37)),(37,pow(2,17,37)),(19,15),(19,17)):
        assert pow(g,36,p)==1 and pow(g,12,p)!=1
        assert sum(pow(g,12*k,p)for k in range(3))%p==0


def labels():
    for p in (1,38,73):
        d=1+(p!=1)
        cells=[]
        for l in range(12//d):
            for i in range(3):
                for s in (1,-1):
                    a=next(x for x in range(111)
                           if (x-s)%3==0 and (x-s*pow(2,l+12*i,37))%37==0)
                    cells.extend(a*p**r%111 for r in range(d))
        assert sorted(cells)==[i for i in range(111)if gcd(i,111)==1]
    assert sum(pow(138294183,i,255297337)for i in range(111))%255297337==0
    assert pow(138294183,111,255297337)==1


def check():
    primary()
    secondary()
    labels()


if __name__=='__main__':
    check()
    print('Local congruences and orbit labels checked.')
