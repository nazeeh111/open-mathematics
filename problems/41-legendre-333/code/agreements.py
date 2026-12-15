"""Short certificates for small one-norm sums or differences at length 37.

All norm, split-prime, parity and coverage calculations use integers. No
ideal arithmetic, floating-point arithmetic, LLL or factor oracle is used.
"""
from collections import Counter
from itertools import product
from math import comb, prod
from pathlib import Path
import json
from separation import primality, require, split_prime, value, valuation, parity_inverse

E=Path(__file__).resolve().parents[1]/'evidence'


def forms(word):
    """All images with a positive entry at zero and a negative entry at one."""
    d=len(word)
    n=(d+1)//2
    a,b=word[:n],word[n:]
    require(d in (3,5,6) and all(type(i) is int and 0<=i<37 for i in word)
            and not set(a).intersection(b),'signed multiset')
    out=set()
    for u,v in ([(a,b)] if d%2 else [(a,b),(b,a)]):
        for i,j in product(set(u),set(v)):
            k=pow(j-i,-1,37)
            w=tuple(sorted(k*(r-i)%37 for r in u)+sorted(k*(r-i)%37 for r in v))
            out.add(w)
    return out


def size(d):
    # Count pairs of disjoint supports of sizes j,k containing 0,1
    # respectively, then positive compositions on the two supports.
    n,m=(d+1)//2,d//2
    return sum(comb(35,j-1)*comb(36-j,k-1)*comb(n-1,j-1)*comb(m-1,k-1)
               for j in range(1,n+1) for k in range(1,m+1))


def norm(t):
    # Matrix of multiplication by t in the basis z^k + z^(-k), k=1..18.
    # Use 1 = -sum_k (z^k + z^(-k)) and fraction-free elimination.
    a=[[t[i-j]+t[(i+j)%37]-2*t[j] for j in range(1,19)] for i in range(1,19)]
    prev=1
    for i in range(17):
        pivot=a[i][i]
        require(pivot!=0,'norm pivot')
        for j in range(i+1,18):
            v=a[j][i]
            for k in range(i+1,18):
                q,r=divmod(a[j][k]*pivot-v*a[i][k],prev)
                require(not r,'exact determinant division')
                a[j][k]=q
        prev=pivot
    require(a[-1][-1]>0,'positive real norm')
    return a[-1][-1]


def quadratic(t,p):
    # For p = -1 mod 37, a nontrivial 37th root cannot be in F_p.
    # Find one factor X^2-hX+1 and return its two coordinate maps.
    for h in range(p):
        if h==2:continue
        a,b=[1],[0]
        for _ in range(37):
            a.append(-b[-1]%p)
            b.append((a[-2]+h*b[-1])%p)
        if (a.pop(),b.pop())==(1,0) and all(sum(x*y for x,y in zip(t,z))%p==0 for z in (a,b)):
            return a,b
    raise ValueError('no quadratic factor')


def expanded(group):
    # Only save one vector when its cyclic reflection also works.
    require(len(group)>0,'empty group')
    if type(group[0]) is int:
        return group,group[:1]+group[:0:-1]
    require(len(group)==2,'pair of vectors')
    return group


def vectors(data,x,t,e,q,d,prove):
    factors,groups=data
    require(len({p for p,k in factors})==len(factors) and
            all(type(k) is int and k>=1 for p,k in factors),'multiplicities')
    require(prod(p**k for p,k in factors)==q,'factorization')
    pairs=[]
    tests=[]
    quadratic_primes=[]
    use_symbol=d==6
    for p,k in factors:
        prove(p)
        if p%37==1:
            pairs.extend(split_prime(t,p,k))
        elif p%37==36 and k==2:
            quadratic_primes.append(p)
        else:
            require(use_symbol and (p,k)==(43,4),'other prime type')
    # At (1-z) ask for one extra power, so the quotient admits a
    # zero-sum representative even if the original evaluation is ramified.
    require(e<36,'range of Taylor test')
    tests.extend((37,[comb(i,j)%37 for i in range(37)]) for j in range(1,e+1))
    todo=set(product(*(range(k+1) for p,m,r,s,k in pairs)))
    if use_symbol:
        # The 37th-power character changes sign at the conjugate root.
        # Each nonsplit factor above is fixed by complex conjugation.
        from agreements111 import c37
        chars=[c37(p,r%p) for p,m,r,s,k in pairs]
        todo={a for a in todo if sum((2*j-row[-1])*v
                for j,row,v in zip(a,pairs,chars))%37==0}
        if any(p==43 for p,k in factors):
            require(not todo,'nonquadratic factor with surviving assignment')
    count=len(todo)
    require(count==2*len(groups),'orientation count')
    if not count:return 0,None
    for p in quadratic_primes:
        tests.extend((p,row) for row in quadratic(t,p))
    inv=parity_inverse(x)
    bound=309 if d%2 else 298
    gaps=[]
    for group in groups:
        for b in expanded(group):
            require(len(b)==37 and all(type(c) is int for c in b) and sum(b)==0,'zero-sum b')
            for p,row in tests:
                require(sum(j*k for j,k in zip(row,b))%p==0,'quadratic or ramified prime')
            bits=sum((c%2)<<j for j,c in enumerate(b))
            v=[(r&bits).bit_count()%2 for r in inv]
            require(sum(v)%2==0 and all((sum(x[(i-j)%37] for j,k in enumerate(v) if k)-b[i])%2==0
                                      for i in range(37)),'parity product')
            gap=bound*sum(v)-sum(c*c for c in b)
            require(gap>0,'norm gap')
            gaps.append(gap)
            ranges=[]
            for p,m,r,s,k in pairs:
                lo=k-valuation(value(b,s,m),p,k)
                hi=valuation(value(b,r,m),p,k)
                require(lo<=hi,'split-prime divisibility')
                ranges.append(range(lo,hi+1))
            todo.difference_update(product(*ranges))
    require(not todo,'missing divisor choice')
    return count,min(gaps)


def check(word,obstruction,prove):
    d=len(word)
    cut=(d+1)//2
    x=[word[:cut].count(j)-word[cut:].count(j) for j in range(37)]
    t=[334]+[0]*36
    for i,j in product(range(d),repeat=2):
        t[word[i]-word[j]]+=1 if (i<cut)!=(j<cut) else -1
    q=norm(t)
    e=valuation(q,37,q.bit_length())
    q//=37**e
    require((1<=e<=3) if d%2 else (e==0),'valuation at 37')
    if type(obstruction) is int and obstruction==0:
        require(q%37!=1,'residue of norm')
        return 'residue',0,None
    require(q%37==1,'normalization')
    if type(obstruction) is int:
        p=obstruction
        prove(p)
        require(p!=37,'ramified prime')
        k=next(j for j in range(1,37) if pow(p,j,37)==1)
        require(k%2==0 and valuation(q,p,q.bit_length())%k,'inert valuation')
        return 'valuation',0,None
    n,g=vectors(obstruction,x,t,e,q,d,prove)
    return 'vectors' if n else 'character',n,g


def verify_table(doc,ds):
    prove=primality(doc['lucas'])
    used=set()
    total=Counter()
    counts={d:Counter() for d in ds}
    for word,obstruction in doc['cases']:
        d=len(word)
        require(d in ds,'one-norm')
        orbit=forms(word)
        key=min(orbit)
        require(key not in used,'duplicate orbit')
        used.add(key)
        total[d]+=len(orbit)
        label,n,g=check(word,obstruction,prove)
        c=counts[d]
        c['classes']+=1
        c[label]+=1
        c['assignments']+=n
        if g is not None:c['gap']=min(c.get('gap',g),g)
    require(all(size(d)==total[d] for d in ds),'incomplete affine coverage')
    for d,c in counts.items():
        print('one-norm',d,'normalized pairs',total[d],dict(c))
    return counts


def verify():
    doc=json.loads((E/'agreements.json').read_text())
    counts=verify_table(doc,(3,5))
    require([counts[d]['classes'] for d in (3,5)]==[19,4129],'agreement classes')
    import agreements111
    agreements111.verify(primality(doc['lucas']))


def six(doc=None):
    if doc is None:doc=json.loads((E/'distance-six.json').read_text())
    counts=verify_table(doc,(6,))
    require(counts[6]['classes']==24940,'distance-six classes')
    return counts[6]


if __name__=='__main__':
    verify()
