"""Finite checks for the weighted residue-class theorem. Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm, prod
from random import Random


def subsets(S):
    return tuple(frozenset(J) for i in range(len(S)+1) for J in combinations(S,i))


def restrict(x, S):
    return tuple(x[i] for i in sorted(S))


def inner(u,v):
    return sum(x*y for x,y in zip(u,v))


def residual(f, X, sets, marked):
    # Indicators of allowed refinements span the functions to be projected out.
    basis=[]
    for S,z in marked:
        for B in sets:
            if not S<=B:
                continue
            for u in sorted({restrict(x,B) for x in X if restrict(x,S)==z}):
                v=[Q(restrict(x,B)==u) for x in X]
                for b in basis:
                    mult=inner(v,b)/inner(b,b)
                    v=[s-mult*t for s,t in zip(v,b)]
                if any(v):
                    basis.append(v)
    g=list(f)
    for b in basis:
        mult=inner(g,b)/inner(b,b)
        g=[s-mult*t for s,t in zip(g,b)]
    assert all(not inner(g,v) for v in basis)
    assert all(f[i]==g[i] for i,x in enumerate(X)
               if not any(restrict(x,S)==u for S,u in marked))
    scale=lcm(*(x.denominator for x in g))
    return [int(t*scale) for t in g]


def components(X, values, indices):
    # Use the common denominator |X| on all components.
    out={}
    for A in subsets(indices):
        groups=defaultdict(list)
        for i,x in enumerate(X):
            groups[restrict(x,A)].append(i)
        f=[0]*len(X)
        for group in groups.values():
            tot=sum(values[i] for i in group)*len(X)//len(group)
            for i in group:
                f[i]=tot
        for B,other in out.items():
            if B<A:
                f=[s-t for s,t in zip(f,other)]
        if any(f):
            out[A]=f
    assert all(sum(c[i] for c in out.values())==len(X)*v for i,v in enumerate(values))
    assert all(inner(c,d)==0 for c,d in combinations(out.values(),2))
    return out


def restrictions(stats):
    rng=Random(55)
    for sizes,D in (((2,3,2),2),((3,2,3),2),((2,2,2,2),2),((2,2,2),3)):
        X=list(product(*(range(n) for n in sizes)))
        indices=frozenset(range(len(sizes)))
        Aset=[S for S in subsets(indices) if len(S)<=D]
        lam=(64*D)**2
        for trial in range(3):
            f=[0]*len(X)
            for S in Aset:
                table={z:rng.randrange(-14,15) for z in sorted({restrict(x,S) for x in X})}
                f=[n+table[restrict(x,S)] for n,x in zip(f,X)]
            marked=[(S,restrict(X[0],S)) for S in Aset if S and max(S)<trial]
            g=residual(f,X,Aset,marked)
            assert any(g)
            comp=components(X,g,indices)
            assert comp.keys()<=set(Aset)
            energy={}
            blocked={}
            table={}
            for S in subsets(indices):
                for z in sorted({restrict(x,S) for x in X}):
                    ids=[i for i,x in enumerate(X) if restrict(x,S)==z]
                    assign={s:t for s,t in zip(sorted(S),z)}
                    h=components([X[i] for i in ids],[g[i] for i in ids],indices-S)
                    e=Q(sum(g[i]**2 for i in ids),len(ids))
                    assert Q(sum(inner(v,v) for v in h.values()),len(ids)**3)==e
                    key=S,z
                    table[key]=ids,h
                    energy[key]=e/lam**len(S)
                    blocked[key]=any(T<=S and tuple(assign[t] for t in sorted(T))==u
                                     for T,u in marked)
                    for B in subsets(indices-S):
                        inc=[sum(v[i] for A,v in comp.items() if A-S==B) for i in ids]
                        assert [len(ids)*v for v in inc]==[
                            len(X)*v for v in h.get(B,[0]*len(ids))]
                        if blocked[key] and B|S in Aset:
                            assert B not in h
                        if B|S not in Aset:
                            # Undo the restriction one subset at a time.
                            check=[Q(0)]*len(ids)
                            for J in subsets(S):
                                if J==S:
                                    continue
                                sub=J,tuple(assign[t] for t in sorted(J))
                                old_ids,old_h=table[sub]
                                for k,i in enumerate(ids):
                                    check[k]+=((-1)**(len(S)-len(J)+1)*
                                       Q(old_h.get(B,[0]*len(old_ids))[old_ids.index(i)],
                                         len(old_ids)))
                            assert check==[Q(t,len(ids)) for t in h.get(B,[0]*len(ids))]
                            stats['inversions']+=1
                    stats['conditioned_tables']+=1
            U=max(val for (S,z),val in energy.items() if S in Aset)
            assert U>0 and max(energy.values())==U
            for (S,z),v in energy.items():
                if blocked[S,z] or S not in Aset:
                    assert v<U
                if v==U:
                    stats['maximizers']+=1
            for A,vals in comp.items():
                assert max(t*t for t in vals)<=len(X)**2*(1+64*D)**(2*D)*U
            stats['products']+=1

    # A separate example has its maximum at a nonempty set of coordinates.
    # The function is zero on the marked branch of the second coordinate
    # after averaging in the first, as required by the projection.
    X=list(product(range(10000),range(2)))
    g=[int(x==0)-int(x==1) for x,y in X]
    assert sum(t for t,(x,y) in zip(g,X) if y==1)==0
    assert Q(1,4096)>Q(inner(g,g),len(X)) and Q(1,4096)>Q(1,4096**2)
    stats['nonempty_peak_examples']+=1


def digits(j):
    return j%16,j%3,(j//3)%3,j%5


def kernel(q,r,A,z):
    # Selected digits may omit the lower places of their prime.
    num=1
    for i,v in zip(sorted(A),z):
        if i==0:
            d=gcd(q,16)
            if r%d!=v%d:
                return Q(0)
            num*=d
        else:
            p=(3,3,5)[i-1]
            if q%(3,9,5)[i-1]==0:
                if digits(r)[i]!=v:
                    return Q(0)
                num*=p
    return Q(num,q)


def crt(stats):
    # A toy product with a grouped coordinate modulo 16, the two
    # ternary digits and one base-five digit. Its full period is 720.
    full=[digits(j) for j in range(720)]
    n=2003
    sample=[digits(j) for j in range(-n,n)]
    sets=subsets(range(4))
    vals={A:sorted({restrict(x,A) for x in full}) for A in sets}
    cells={A:[restrict(x,A) for x in full] for A in sets}
    sample_cells={A:[restrict(x,A) for x in sample] for A in sets}
    for q in (18,20,24,30,45,64,80,144,180,2**30):
        r=7%q
        obs=[j%q==r for j in range(-n,n)]
        K={(A,z):kernel(q,r,A,z) for A in sets for z in vals[A]}
        for A in sets:
            counts=Counter(sample_cells[A])
            hits=Counter(x for x,t in zip(sample_cells[A],obs) if t)
            if q<1000:
                N=lcm(720,q)
                exact=Counter(restrict(digits(j),A) for j in range(r,N,q))
            for z in vals[A]:
                if q<1000:
                    assert Q(exact[z]*len(vals[A]),N)==K[A,z]
                assert abs(Q(hits[z],counts[z])-K[A,z])<=Q(2*len(vals[A]),2*n)
                if q>1000:
                    assert K[A,z]<=Q(1,16**2)
                stats['finite_conditionals']+=1
            numerators=[int(q*K[A,x]) for x in cells[A]]
            for S in sets:
                totals=Counter()
                for z,y in zip(cells[S],numerators):
                    totals[z]+=y
                for z in vals[S]:
                    u=tuple(v for i,v in zip(sorted(S),z) if i in A)
                    assert totals[z]*len(vals[S])==len(full)*q*K[S&A,u]
                    stats['projection_identities']+=1


def charges(stats):
    # Use smaller weights for exact finite examples with nonempty marks.
    # The pointwise majorant and its expectation remain valid for kappa>=1.
    sets=subsets(range(3))
    X=list(product(range(3),range(3),range(5)))
    D=2
    vocab=[A for A in sets if len(A)<=D]
    kappa=2
    terms=[((0,2),(1,4),18),((1,2),(2,2),36),((0,1),(2,2),20)]
    def density(t,J,x):
        names, assignment, weight=t
        ans=Q(1,weight)
        for j,a in zip(names,assignment):
            if j in J:
                if x[j]!=a:
                    return Q(0)
                ans*=5 if j==2 else 3
        return ans
    def score(A,x):
        return sum(kappa**(len(t[0])-len(J))*density(t,J,x)
                   for t in terms for J in subsets(A&set(t[0])))
    # Calibrate all scores by a common factor to fit the toy product.
    scores={(A,x):score(A,x)/6 for A in sets for x in X}
    marks={(A,x) for A in vocab for x in X
           if scores[A,x]>=Q(1,8)*(1+Q(len(A),D))}
    Z={x for A,x in marks}
    assert 0<len(Z)<len(X)
    stats['points_in_marks']+=len(Z)
    for S in vocab:
        for z in sorted({restrict(x,S) for x in X}):
            Y=[x for x in X if restrict(x,S)==z]
            if any((A,Y[0]) in marks for A in subsets(S)):
                continue
            def majorant(x):
                return sum(kappa**(len(t[0])-len(J))*density(t,J,x)/6
                           for t in terms for J in subsets(t[0]) if not J<=S)
            assert all(int(x in Z)<=8*D*majorant(x) for x in Y)
            mean=sum(majorant(x) for x in Y)/len(Y)
            assert mean<=scores[S,Y[0]]*((1+Q(1,kappa))**2-1)
            stats['unmarked_fibres']+=1


def polynomial_averages(stats):
    # The prefix-discrepancy estimate is stronger than the norm bound
    # used in the proof. Test it directly on both intervals.
    rng=Random(2026)
    for n,degree in product((37,256,1009),(0,1,2,5)):
        def poly():
            co=[rng.randint(-7,7) for _ in range(degree+1)]
            return lambda j:sum(c*j**k for k,c in enumerate(co))
        u,v=poly(),poly()
        for base in (-n,0):
            seq=[u(t)*v(t) for t in range(base,base+n)]
            var=abs(seq[-1])+sum(abs(s-t) for s,t in zip(seq,seq[1:]))
            for q in (1,2,3,7,23,174,2**200):
                for r in {0,q-1,n%q}:
                    hit=sum(seq[(r-base)%q::q])
                    assert abs(hit*q-sum(seq))<=q*var
                    stats['polynomial_averages']+=1
    # Two monomials summed on a period and its intersection with a
    # second class. Compare the diagonal average with the independent
    # product evaluation, including the division by the period.
    for n in (125,751):
        seq=[(2*j+5)*(j*j-1) if j<0 else (1-j)*(j+9) for j in range(-n,n)]
        var=sum(abs(p[-1])+sum(abs(s-t) for s,t in zip(p,p[1:]))
                for p in (seq[:n],seq[n:]))
        for q in (15,18,23,30,72):
            for h in (3,7,8,12):
                L=lcm(q,h)
                over=[(t%h)**2 if t%q==7 else 0 for t in range(L)]
                empirical=sum(u*over[j%L] for j,u in enumerate(seq,-n))
                main=Q(sum(seq)*sum(over),L)
                assert abs(empirical-main)<=sum(over)*var
                stats['sample_comparisons']+=1


def blocked_primes(stats):
    # B=3, D=4. Group residues mod 12. Retain the next two binary
    # digits as a single block, plus two independent ternary digits.
    def coordinates(j):
        return j%12,(j//4)%4,(j//3)%3,(j//9)%3
    full=[coordinates(j) for j in range(432)]
    assert len(set(full))==432
    for q in (8,9,16,24,27,32,40,48,54,72,96,128,144,216,432,864,1008):
        residue=11%q
        divisors=(gcd(q,12),gcd(q//gcd(q,4),4),
                  gcd(q//gcd(q,3),3),gcd(q//gcd(q,9),3))
        for A in subsets(range(4)):
            denominator=prod(divisors[i] for i in A)
            values={restrict(x,A) for x in full}
            modulus=lcm(432,q)
            actual=Counter(restrict(coordinates(j),A)
                           for j in range(residue,modulus,q))
            for z in values:
                accepted=all((value-coordinates(residue)[i])%divisors[i]==0
                             for i,value in zip(sorted(A),z))
                pred=Q(denominator,q) if accepted else 0
                assert pred==Q(actual[z]*len(values),modulus)
                stats['block_conditionals']+=1
    # Complete the last partial block, including positions above P.
    for B in (4,5,8,16,25,31):
        for D in range(3,8):
            P=B**(D-1)
            for q in range(1,min(P,5000)+1):
                v=q
                blocked=1
                names=0
                for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67):
                    if v==1:
                        break
                    m=0
                    while v%p==0:
                        m+=1
                        v//=p
                    u=1
                    while p**u<B:
                        u+=1
                    extra=max(0,m-u) if p<=B else m
                    t=(extra+u-1)//u
                    blocked*=p**(u*t)
                    names+=t
                if v>1:
                    assert v>B
                    names+=1
                    blocked*=v
                assert names<=D-1 and q%blocked==0 and blocked>=B**names
                stats['small_periods']+=1


def weighted_averages(stats):
    rng=Random(12)
    for n,r in product((47,241,1229),(0,1,2,4,9,13)):
        # The same scalar clears the denominators in every comparison.
        weights=[((2*k+1)*(2*n-2*k-1))**(2*r) for k in range(n)]*2
        def values():
            out=[]
            for start in (-n,0):
                coef=[rng.randint(-4,4) for _ in range(r+1)]
                out.extend(sum(c*j**k for k,c in enumerate(coef))
                           for j in range(start,start+n))
            return out
        u,v=values(),values()
        fac=sum(t*s*s for t,s in zip(weights,u))*sum(t*s*s for t,s in zip(weights,v))
        seq=[t*a*b for t,a,b in zip(weights,u,v)]
        total=sum(seq)
        for q in (1,2,3,7,23,174,2**200):
            for z in {0,q-1,n%q}:
                hit=sum(seq[(z+n)%q::q])
                diff=q*hit-total
                assert (n*diff)**2<=(3072*(r+1)*q)**2*fac
                stats['weighted_averages']+=1


def rank(vectors):
    # A minor of order at most four with zero-one entries is < 127 by
    # Hadamard's inequality, so reduction mod 127 preserves all these ranks.
    pivots={}
    for v in vectors:
        v=list(v)
        for i,t in enumerate(v):
            if not t:
                continue
            if i not in pivots:
                inv=pow(t,-1,127)
                pivots[i]=[(a*inv)%127 for a in v]
                break
            v[:]=[(a-t*b)%127 for a,b in zip(v,pivots[i])]
    return len(pivots)


def tiny_steps(stats):
    for n in range(1,5):
        columns=sorted({tuple(int(j%p==r) for j in range(-n,n))
                      for p in range(1,2*n+1) for r in range(p)})
        goal=(0,)*n+(1,)*n
        for m in range(n):
            for cols in combinations(columns,m):
                assert rank(cols+(goal,))==rank(cols)+1, (n,cols)
                stats['step_spans']+=1
        assert tuple(sum(int(j%(2*n)==r) for r in range(n))
                     for j in range(-n,n))==goal


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("This audit requires assertions. Remove -O.")
    stats=Counter()
    tiny_steps(stats)
    print('Small steps',dict(stats),flush=True)
    blocked_primes(stats)
    weighted_averages(stats)
    charges(stats)
    polynomial_averages(stats)
    crt(stats)
    print('Digit checks',dict(stats),flush=True)
    restrictions(stats)
    print('All checks passed',dict(stats))
