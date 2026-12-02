"""Bounded all-prime filter classification by exact first-deviation residuals.

Every original determinant-exception prefix is solved separately over its field.
No raw fold search. See global_filters.md for the finite-completeness argument.
"""
from collections import Counter, deque
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import argparse
import json
import time
import low_degree as L
import prefix_filters as P

FACTOR_LIMIT = 1000000
_sieve = bytearray(b'\1') * (FACTOR_LIMIT+1)
_sieve[:2] = b'\0\0'
for _j in range(2,isqrt(FACTOR_LIMIT)+1):
    if _sieve[_j]:
        _sieve[_j*_j:: _j] = b'\0' * ((FACTOR_LIMIT-_j*_j)//_j+1)
PRIMES = [j for j in range(2,FACTOR_LIMIT+1) if _sieve[j]]


@lru_cache(maxsize=None)
def factors(n):
    out = set()
    if n < 1:
        raise ValueError('positive factorization input required')
    if isqrt(n) > FACTOR_LIMIT:
        raise RuntimeError(f'exact trial-factor cap: {n}')
    for p in PRIMES:
        if p*p > n:
            break
        while n%p == 0:
            out.add(p);n//=p
    if n>1:
        out.add(n)
    return tuple(sorted(out))


@lru_cache(maxsize=None)
def root_minus_one(p):
    assert p%4 == 1
    a=2
    while pow(a,(p-1)//2,p) != p-1:
        a+=1
    root=pow(a,(p-1)//4,p)
    assert root*root%p == p-1
    return min(root,p-root)


def trimmed(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return tuple(a)


def divide(a,b,p):
    a=list(trimmed(x%p for x in a));q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        shift=len(a)-len(b);value=a[-1]*pow(b[-1],-1,p)%p;q[shift]=value
        for j,x in enumerate(b):a[j+shift]=(a[j+shift]-value*x)%p
        a=list(trimmed(a))
    return trimmed(q),tuple(a)


def primitive(w,p):
    a,b=w,tuple(reversed(w))
    while b:a,b=b,divide(a,b,p)[1]
    h=tuple(x*pow(a[-1],-1,p)%p for x in a)
    v,rem=divide(w,h,p);assert not rem
    c=pow(h[0],-1,p)
    assert tuple(reversed(h)) == tuple(c*x%p for x in h)
    assert c*c%p == 1
    normalized=tuple(x*pow(v[0],-1,p)%p for x in v)
    return normalized,c == p-1


def exact_first_residuals(lift,state_cap):
    denominator,w=L.integer_lift(lift);degree=len(w)-1
    def step(state,letter):
        history=(letter,)+state
        real=sum(w[degree-k][0]*a+w[k][1]*b for k,(a,b) in enumerate(history))
        imag=sum(w[degree-k][1]*a-w[k][0]*b for k,(a,b) in enumerate(history))
        return (real,imag),history[:degree]
    initial=(L.ZERO,)*degree;seen={initial};pending=deque([initial]);norms=set()
    def record(value):
        x,y=value
        if not(x or y):return
        while x%2==0 and y%2==0:x//=2;y//=2
        norms.add(x*x+y*y)
    while pending:
        state=pending.popleft()
        for letter in L.LETTERS:
            residual,target=step(state,letter)
            if residual!=(0,0):record(residual)
            elif target not in seen:
                seen.add(target);pending.append(target)
                if len(seen)>state_cap:raise RuntimeError('exact-complex state cap')
        padded=state
        for _ in range(degree):
            residual,padded=step(padded,L.ZERO)
            if residual!=(0,0):record(residual);break
        else:
            assert state==initial # Complex injectivity forbids a nonempty exact word.
    primes={p for norm in norms for p in factors(norm) if p%4==1}
    return primes,denominator,len(seen),max(norms,default=0)


def exceptional_solutions(record,p,space_cap):
    root=root_minus_one(p);size=len(record['rhs'])
    matrix=[[int(x+root*y)%p for x,y in row] for row in record['matrix']]
    rhs=[int(x+root*y)%p for x,y in record['rhs']]
    rows=[a[:]+[b] for a,b in zip(matrix,rhs)];pivots=[]
    for col in range(size):
        pivot=next((j for j in range(len(pivots),size) if rows[j][col]),None)
        if pivot is None:continue
        target=len(pivots);rows[target],rows[pivot]=rows[pivot],rows[target]
        inv=pow(rows[target][col],-1,p);rows[target]=[x*inv%p for x in rows[target]]
        for j in range(size):
            if j!=target and rows[j][col]:
                value=rows[j][col];rows[j]=[(x-value*y)%p for x,y in zip(rows[j],rows[target])]
        pivots.append(col)
    if any(not any(row[:size]) and row[-1] for row in rows):return set(),None
    free=[j for j in range(size) if j not in pivots]
    if p**len(free)>space_cap:raise RuntimeError(f'exceptional space cap at p{p}, nullity{len(free)}')
    result=set()
    for assignment in product(range(p),repeat=len(free)):
        value=[0]*size
        for j,x in zip(free,assignment):value[j]=x
        for row,pivot in zip(rows,pivots):value[pivot]=(row[-1]-sum(row[j]*value[j] for j in free))%p
        assert all(sum(x*y for x,y in zip(row,value))%p==b for row,b in zip(matrix,rhs))
        result.add((1,)+tuple(value)+(record['sigma']*root%p,))
    return result,len(free)


def positive_word(automaton):
    initial,_,outgoing,_,final=automaton;pending=deque([initial]);previous={initial:None}
    while pending:
        state=pending.popleft()
        if state!=initial and state in final:
            word=[]
            while previous[state] is not None:state,letter=previous[state];word.append(letter)
            return tuple(reversed(word))
        for letter,target in outgoing[state]:
            if target not in previous:previous[target]=state,letter;pending.append(target)
    return None


def verify_word(word,w,p,root):
    d=len(w)-1
    for j in range(len(word)+d):
        assert sum(w[d-k]*word[j-k][0]-root*w[k]*word[j-k][1]
                   for k in range(d+1) if 0<=j-k<len(word))%p==0


def gaussian_integer_divide(a,b):
    norm=b[0]*b[0]+b[1]*b[1]
    x=a[0]*b[0]+a[1]*b[1]
    y=a[1]*b[0]-a[0]*b[1]
    assert x%norm==y%norm==0
    return x//norm,y//norm


def bareiss_solve(matrix,rhs):
    size=len(rhs)
    if not size:return (), (1,0)
    rows=[list(row)+[b] for row,b in zip(matrix,rhs)]
    previous=(1,0);sign=1
    for k in range(size-1):
        pivot=next(j for j in range(k,size) if rows[j][k]!=(0,0))
        if pivot!=k:rows[k],rows[pivot]=rows[pivot],rows[k];sign=-sign
        value=rows[k][k]
        for i in range(k+1,size):
            for j in range(k+1,size+1):
                numerator=L.add(L.multiply(value,rows[i][j]),L.scale(L.multiply(rows[i][k],rows[k][j]),-1))
                rows[i][j]=gaussian_integer_divide(numerator,previous)
            rows[i][k]=(0,0)
        previous=value
    solution=[(0,0)]*size
    for i in range(size-1,-1,-1):
        value=rows[i][-1]
        for j in range(i+1,size):value=L.add(value,L.scale(L.multiply(rows[i][j],solution[j]),-1))
        solution[i]=L.divide(value,rows[i][i])
    determinant=L.scale(rows[-1][-2],sign)
    for row,b in zip(matrix,rhs):
        value=(0,0)
        for a,x in zip(row,solution):value=L.add(value,L.multiply(a,x))
        assert value==b
    return tuple(solution),determinant


def fast_cases(degree):
    size=degree-1
    for bits in product((-1,1),repeat=2*size+1):
        sigma=bits[0];a=(1,)+bits[1:size+1];b=(sigma,)+bits[size+1:]
        at=lambda poly,j:poly[j] if 0<=j<len(poly) else 0
        matrix=[[(at(a,j-degree+t),-at(b,j-t)) for t in range(1,degree)] for j in range(1,degree)]
        rhs=[(0,b[j]-sigma*a[j]) for j in range(1,degree)]
        middle,determinant=bareiss_solve(matrix,rhs)
        norm=determinant[0]**2+determinant[1]**2
        assert norm>0
        yield dict(sigma=sigma,a=a,b=b,matrix=matrix,rhs=rhs,
                   lift=(L.ONE,)+middle+(L.scale(L.I,sigma),),determinant_norm=norm)


def fast_self_test():
    for degree in range(1,5):
        for fast,reference in zip(fast_cases(degree),P.cases(degree)):
            assert fast['lift']==reference['lift'] and fast['determinant_norm']==reference['determinant_norm']
    for degree in (5,6,7,8):
        for index,record in enumerate(fast_cases(degree)):
            if index>=5:break
            value,determinant=P.solve_gaussian(record['matrix'],record['rhs'])
            assert value==record['lift'][1:-1]
            assert determinant[0]**2+determinant[1]**2==record['determinant_norm']


def classify(degree,args,clock,cache):
    began=time.monotonic();records=[];lifts=set();exceptions=[];norms=Counter()
    def budget():
        if time.monotonic()-clock>args.seconds_cap:raise RuntimeError('elapsed-time cap')
    for record in fast_cases(degree):
        budget();records.append(record);lifts.add(record['lift']);norms[record['determinant_norm']]+=1
        for p in factors(record['determinant_norm']):
            if p%4==1:exceptions.append((p,record))
    assert len(records)==1<<(2*degree-1)
    assert {tuple((x,-y) for x,y in w) for w in lifts}==lifts
    print(json.dumps(dict(type='prefixes',degree=degree,prefixes=len(records),lifts=len(lifts),
                          determinant_norms=dict(norms),exceptional_prefix_prime_pairs=len(exceptions),
                          seconds=time.monotonic()-began)),flush=True)
    candidates=set();residual_primes=set();exact_states=0;max_norm=0
    for lift in sorted(lifts):
        budget();primes,denominator,count,largest=exact_first_residuals(lift,args.exact_state_cap)
        exact_states+=count;max_norm=max(max_norm,largest);residual_primes.update(primes)
        for p in primes:
            if denominator%p:
                candidates.add((p,L.reduce_filter(lift,p,root_minus_one(p))))
        if len(candidates)>args.filter_cap:raise RuntimeError('candidate-filter cap')
    exception_spaces=Counter()
    for p,record in exceptions:
        budget();solutions,nullity=exceptional_solutions(record,p,args.space_cap)
        exception_spaces[(p,nullity)]+=1
        candidates.update((p,w) for w in solutions)
        if len(candidates)>args.filter_cap:raise RuntimeError('candidate-filter cap')
    canonical=''.join(f'{p}:'+','.join(map(str,w))+'\n' for p,w in sorted(candidates))
    print(json.dumps(dict(type='candidates',degree=degree,candidates=len(candidates),
                          residual_primes=sorted(residual_primes),exact_states=exact_states,
                          largest_residual_norm=max_norm,seconds=time.monotonic()-began)),flush=True)
    admitted=[];dfa_states=0;new_primitives=set();max_states=0
    for p,w in sorted(candidates):
        budget();v,flip=primitive(w,p);key=p,v
        if key not in cache:
            automaton=L.graph(v,p,root_minus_one(p));dfa_states+=len(automaton[1]);max_states=max(max_states,len(automaton[1]))
            if dfa_states>args.dfa_state_cap:raise RuntimeError('DFA-state cap')
            word=positive_word(automaton)
            if word is not None:verify_word(word,v,p,root_minus_one(p))
            cache[key]=word
        word=cache[key]
        if word is not None:
            transformed=tuple((a,-b if flip else b) for a,b in word)
            verify_word(transformed,w,p,root_minus_one(p))
            admitted.append((p,w,len(v)-1,len(word)))
            if len(v)==len(w):new_primitives.add((p,v,len(word)))
    result=dict(degree=degree,prefixes=len(records),gaussian_lifts=len(lifts),
                determinant_norms=dict(norms),exception_prefixes=len(exceptions),
                exception_spaces={str(k):v for k,v in exception_spaces.items()},
                candidates=len(candidates),candidate_sha256=sha256(canonical.encode()).hexdigest(),
                first_residual_primes=sorted(residual_primes),exact_states=exact_states,
                maximum_residual_norm=max_norm,dfa_states=dfa_states,maximum_dfa_states=max_states,
                admitted_count=len(admitted),primitive_admitted=sorted(new_primitives),
                admitted=admitted,seconds=time.monotonic()-began)
    print(json.dumps(dict(type='degree_complete',**result)),flush=True)
    return result


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--degrees',type=int,nargs='+',default=[1,2,3,4])
    cli.add_argument('--seconds-cap',type=float,default=180)
    cli.add_argument('--space-cap',type=int,default=100000)
    cli.add_argument('--filter-cap',type=int,default=300000)
    cli.add_argument('--exact-state-cap',type=int,default=100000)
    cli.add_argument('--dfa-state-cap',type=int,default=5000000)
    cli.add_argument('--output',type=Path)
    args=cli.parse_args()
    if any(not 1<=d<=8 for d in args.degrees):cli.error('degrees must be in1..8')
    fast_self_test()
    clock=time.monotonic();results=[];cache={}
    try:
        for d in args.degrees:results.append(classify(d,args,clock,cache))
        report=dict(type='complete',degrees=results,source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),seconds=time.monotonic()-clock)
    except RuntimeError as error:
        report=dict(type='capped',reason=str(error),degrees=results,seconds=time.monotonic()-clock)
    if args.output:args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(type=report['type'],completed_degrees=[r['degree'] for r in results],seconds=report['seconds'],reason=report.get('reason'))),flush=True)
    if report['type']!='complete':raise SystemExit(1)


if __name__=='__main__':main()
