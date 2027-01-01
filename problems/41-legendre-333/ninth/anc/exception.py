"""Check the full signed-disagreement placements for a rational order-nine power.
The columns and arithmetic tests come from the eight-disagreement paper.
"""
from pathlib import Path
import json,lzma
from itertools import permutations,product
from math import isqrt,gcd
from collections import Counter
import sys
HERE=Path(__file__).resolve().parent
# The source bundle places the dependencies here. In a repository
# checkout, import the identical checkers from the companion articles.
if not (HERE/'units.py').is_file():
    sys.path[:0]=[str(HERE.parents[1]/folder/'anc')for folder in ('eight','opposite')]
import ec_proofs
import units as U
import retained as R
import margins,ninth
if not __debug__:raise RuntimeError("Enable assertions.")

def verify(data):
    R.smaller.ramification()
    primes=ec_proofs.proven(data['primes'])
    words=list(ninth.classes())
    M=[tuple(m) for i,p,m,k,h in margins.prescribed_codes()]
    assert len(words)==184 and sum(a[-1] for a in words)==10560
    left=set(range(len(words)))
    counts=Counter();full=Counter()
    for j,short,q,tag,*info in data['cases']:
        left.remove(j)
        i,v,count=words[j]
        assert list(map(list,v))==short
        x=[0]*111
        for a,z in v:x[a]=z
        assert U.mass(x)==8 and [sum(x[t::3]) for t in range(3)]==[-3,0,3]
        t=U.target(x)
        assert 270**36<=q<=334**36 and R.mixed_norm(t)==q and gcd(q,666)==1
        if tag=='order':
            # A coprime factor must itself be 1 modulo 111.
            # Its primality is unnecessary.
            d,=info
            assert d>1 and q%d==0 and gcd(d,q//d)==1 and d%111!=1
        else:
            assert tag in ('norm','symbol')
            if tag=='symbol':
                factors,fixed,parts,valid=info
                assert not fixed and not valid and 1<=len(factors)<=5
                assert all(p%111==1 and e==1 for p,e in factors)
            R.certify(x,t,q,primes,R.margin_norm(M[i]),[tag,*info])
        counts[tag]+=1;full[tag]+=count
    print('Certified projections',sum(counts.values()),sorted(counts.items()))
    print('Certified placements',sum(full.values()),sorted(full.items()))
    print('Remaining',len(left),sum(words[j][-1] for j in left),sorted(left))
    assert len(left)==13 and sum(full.values())==9864
    assert counts==Counter(order=140,norm=21,symbol=10)
    return left

def placements():
    # Regenerate signed rows, with no dependence on their order in a file.
    classes=list(ninth.classes())
    table={(k,w):j for j,(k,w,count)in enumerate(classes)}
    assert len(table)==184
    result={}
    for i,p,m,k,h in margins.prescribed_codes():
        for z in (1,4):
            rows=(z,2,5,8,5-z,0,3,6)
            for a,b in product(set(permutations(p[:4])),set(permutations(p[4:]))):
                # Solve r mod 9, c mod 37 by scanning nine possible row numbers.
                u=tuple(sorted((next(r+9*h for h in range(37)if (r+9*h)%37==c),
                                1 if t<4 else -1)for t,(r,c)in enumerate(zip(rows,a+b))))
                assert u not in result
                s=Counter()
                for t,e in u:s[t%111]+=e
                result[u]=table[i,tuple(sorted(s.items()))]
    assert len(result)==10560
    assert Counter(result.values())==Counter({j:t[2]for j,t in enumerate(classes)})
    return result

def orbit(u):
    # Preserves every column, and each of the rows 1, 4, 7.
    # On the other rows this is one three-cycle in each residue mod 3.
    assert 112%9==4 and 112%37==1 and pow(112,3,333)==1
    return {tuple(sorted(((7+pow(112,k,333)*(t-7))%333,s)for t,s in u))for k in range(3)}

def lifted_root(p,f):
    # Coefficients increase from the constant term, and f is monic.
    d=len(f)-1
    assert type(p)is int and p>2 and all(p%a for a in range(2,isqrt(p)+1))
    assert d in (2,6) and f[-1]==1 and all(type(t)is int and 0<=t<p for t in f)
    assert pow(p,d//2,333)==332 and all(pow(p,j,333)!=1 for j in range(1,d))
    n=p*p
    one=[1]+[0]*(d-1)
    def mul(a,b):
        u=[0]*(2*d-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):u[i+j]+=x*y
        for k in range(2*d-2,d-1,-1):
            for j in range(d):u[k-d+j]-=u[k]*f[j]
        return [v%n for v in u[:d]]
    def power(a,k):
        out=one
        for bit in bin(k)[2:]:
            out=mul(out,out)
            if bit=='1':out=mul(out,a)
        return out
    z=power([0,1]+[0]*(d-2),p**d)
    assert [v%p for v in z]==[0,1]+[0]*(d-2)
    roots=[one]
    for i in range(333):roots.append(mul(roots[-1],z))
    assert roots[-1]==one
    for k in (9,111):
        # Exclude every factor on which the order could be smaller.
        h=[a-b for a,b in zip(roots[k],one)]
        assert [v%p for v in power(h,p**d-1)]==one
    return roots,mul

def local(u,p,f):
    roots,mul=lifted_root(p,f)
    def evaluate(sign):
        return [sum(s*roots[(sign*j)%333][k]for j,s in u)for k in range(len(f)-1)]
    v=mul(evaluate(1),evaluate(-1))
    t=[(334*(k==0)-w)%(p*p)for k,w in enumerate(v)]
    assert any(t) and all(a%p==0 for a in t)
    return t

def direct(data,left):
    words=placements()
    todo={u:j for u,j in words.items()if j in left}
    start=len(todo)
    seen=set()
    degree=Counter()
    for j,x,p,f in data:
        assert len(x)==16 and all(type(a)is int for a in x)
        u=tuple(zip(x[::2],x[1::2]))
        assert u in todo and todo[u]==j
        local(u,p,f)
        degree[len(f)-1]+=1
        orbit_u=orbit(u)
        assert len(orbit_u)==3
        for v in orbit_u:
            assert todo.pop(v)==j
        seen.add(u)
    remain={min(orbit(u))for u in todo}
    assert len(remain)*3==len(todo)
    assert degree==Counter({2:94,6:6}) and len(todo)==396
    print('Primitive exclusions',len(seen),start-len(todo),'by degree',sorted(degree.items()))
    print('Unexcluded',len(remain),'orbits and',len(todo),'placements',sorted(Counter(todo.values()).items()))
    print('Total excluded',len(words)-len(todo),'of',len(words))
    return sorted([[words[u],[v for pair in u for v in pair]]for u in remain])

def archive(path):
    raw=path.read_bytes()
    return json.loads(lzma.decompress(raw)if path.suffix=='.xz'else raw)

def run(folder=HERE):
    left=verify(archive(folder/'order111.json.xz'))
    remaining=direct(archive(folder/'order333.json.xz'),left)
    assert remaining==archive(folder/'remaining.json')
    return remaining

if __name__=='__main__':run()
