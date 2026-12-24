"""Check the small norm equation, column obstruction and examples using integers."""
from itertools import combinations
from math import isqrt
from collections import defaultdict

if not __debug__:
    raise SystemExit('Enable Python assertions.')

P = 167
MOD = 1999


def prime(p):
    assert p > 1 and all(p % d for d in range(2, isqrt(p)+1))


def coefficients(eps, k):
    # Apply the character to each of 1,r,...,r^5 in the seed coefficient.
    r, z = pow(3,222,MOD), pow(3,54,MOD)
    assert pow(r,9,MOD)==1 and pow(r,3,MOD)!=1
    assert pow(z,37,MOD)==1 and z!=1
    return [sum(eps**i * pow(r,(k*j*2**i)%9,MOD) * pow(z,2**i,MOD)
                for i in range(36)) % MOD for j in range(6)]


def shell(eps):
    # The first pair is x0,y0. The other two pairs are even.
    n = 4*P**2
    r = n//148
    a = isqrt(4*r//3)
    bynorm = defaultdict(list)
    for x in range(-a,a+1):
        for y in range(-a,a+1):
            norm = x*x-x*y+y*y
            if norm<=r and x%2==0 and y%2==0:
                bynorm[norm].append((x,y))
    alpha, beta = (1,111) if eps==1 else (37,3)
    h = isqrt(n//alpha)
    for t in range(-(h//2)*2,h+1,2):
        assert t%2==0
        u = isqrt((n-alpha*t*t)//beta)
        for y in range(-u,u+1):
            x = (t+y)//2
            v = n-alpha*t*t-beta*y*y
            if y%2 or x%2!=1 or v%148:
                continue
            for i,pairs in bynorm.items():
                for b,e in bynorm.get(v//148-i,()):
                    for a,d in pairs:
                        yield x,a,b,y,d,e


def check_shell():
    prime(P)
    prime(MOD)
    assert {pow(2,i,37) for i in range(36)}==set(range(1,37))
    for eps,expected in [(1,[97298,34,2]),(-1,[82656,12,0])]:
        weights = [(coefficients(eps,k),coefficients(eps,-k)) for k in [1,2]]
        counts = [0,0,0]
        found = []
        for v in shell(eps):
            counts[0] += 1
            for j,(a,b) in enumerate(weights):
                x = sum(i*t for i,t in zip(a,v))
                y = sum(i*t for i,t in zip(b,v))
                if (x*y-P*P)%MOD:
                    break
                counts[j+1] += 1
            else:
                found.append(v)
        assert counts==expected
        assert sorted(found)==([(s*P,0,0,0,0,0) for s in (-1,1)] if eps==1 else [])
        print('Scalar',eps,counts,found)


def obstruction():
    q = 427423
    prime(q)
    assert q%37==36
    terms = [2,-172]
    for i in range(2,19):
        terms.append(-172*terms[-1]-81**2*terms[-2])
    value = 81**18 + sum(terms[i]*81**(18-i) for i in range(1,19))
    assert value%q==0 and value//q%q==64948
    print('Real norm',value,'residue modulo q squared',value%(q*q))
    assert 3*97**2>167**2


def signs(x,n):
    return tuple(1-2*(i in x) for i in range(n))


def cross(a,b):
    n = len(a)
    return tuple(sum(a[(i+s)%n]*b[i] for i in range(n)) for s in range(n))


def reverse(a):
    return (a[0],)+a[:0:-1]


def orbit(a,b):
    return {(x[i:]+x[:i],y[i:]+y[:i])
            for x,y in [(a,b),(reverse(b),reverse(a))] for i in range(len(a))}


def short(n):
    bylag = defaultdict(list)
    for x in combinations(range(n),(n-1)//2):
        a = signs(x,n)
        bylag[cross(a,a)[1:]].append(a)
    seen = {}
    count = 0
    for l,alist in bylag.items():
        blist = bylag.get(tuple(-2-i for i in l),())
        for a in alist:
            for b in blist:
                if (a,b) in seen:
                    continue
                o = orbit(a,b)
                key = cross(a,b)
                assert len(o)==2*n and key not in seen
                seen[key] = True
                for x,y in o:
                    assert cross(x,y)==key and (x,y) not in seen
                    seen[x,y] = True
                    count += 1
    print('Length',n,'ordered pairs',count,'different cross-correlations',count//(2*n))
    assert count


def example():
    a = signs({i*i%31 for i in range(1,31)},31)
    b = signs({1,2,3,4,6,7,9,12,13,19,20,21,24,28,30},31)
    assert sum(a)==sum(b)==1
    assert cross(a,a)==cross(b,b)==(31,)+(-1,)*30
    for i in range(1,31):
        for j in range(31):
            assert any(a[k]!=b[(i*k+j)%31] for k in range(31))
    print('Length 31 has inequivalent pairs with the same cross-correlation.')


if __name__=='__main__':
    check_shell()
    obstruction()
    for n in [5,9,13]:
        short(n)
    example()
