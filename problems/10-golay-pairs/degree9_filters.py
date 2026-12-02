"""One-worker all-odd-prime filter classification in degree nine.

This streams original prefixes, solving every determinant exception at once.
Only compact integer keys survive each iteration. A finite syndrome automaton
checks positive-word existence without storing every history transition.
"""
import argparse
from collections import Counter, deque
from hashlib import sha256
import json
from pathlib import Path
import time
import global_filters as G
import low_degree as L


def key(p,w):
    width=(p.bit_length()+7)//8
    return bytes([width])+b"".join(x.to_bytes(width,"big") for x in (p,*w))


def unpack(k):
    width=k[0]
    ns=tuple(int.from_bytes(k[i:i+width],"big") for i in range(1,len(k),width))
    return ns[0],ns[1:]


def syndrome_word(w,p,root):
    # A state lists the next d residual coefficients due to processed signs.
    # The next letter must cancel the first. Shift and add the remaining
    # impulse coefficients; equality after all terminal zeros means state 0.
    d=len(w)-1
    if not d:
        return None,1
    allowed={}
    for a,b in L.LETTERS:
        terms=tuple((w[d-k]*a-root*w[k]*b)%p for k in range(d+1))
        allowed.setdefault(-terms[0]%p,[]).append(((a,b),terms[1:]))
    initial=(0,)*d
    prior={initial:None}
    todo=deque([initial])
    while todo:
        v=todo.popleft()
        for letter,contrib in allowed.get(v[0],()):
            new=tuple((x+y)%p for x,y in zip(v[1:],contrib))+(contrib[-1],)
            if new==initial:
                word=[letter]
                while v!=initial:
                    v,letter=prior[v]
                    word.append(letter)
                return tuple(reversed(word)),len(prior)
            if new not in prior:
                prior[new]=(v,letter)
                todo.append(new)
    return None,len(prior)


def progress(**fields):
    print(json.dumps(fields,sort_keys=True),flush=True)


def classify(d):
    t0=time.monotonic()
    candidates=set()
    seen_lifts=set()
    dets,exc=Counter(),Counter()
    primes=set()
    states=maximum=0
    for i,record in enumerate(G.fast_cases(d),1):
        norm=record["determinant_norm"]
        dets[norm]+=1
        for p in G.factors(norm):
            if p%4==1:
                ws,null=G.exceptional_solutions(record,p,1_000_000)
                exc[p,null]+=1
                candidates.update(key(p,w) for w in ws)
        lift=record["lift"]
        denom,ws=L.integer_lift(lift)
        ident=tuple(z for c in ws for z in c)
        # w[0] contains the common denominator because W_0=1.
        if ident not in seen_lifts:
            seen_lifts.add(ident)
            ps,denom2,count,mx=G.exact_first_residuals(lift,100_000)
            assert denom2==denom
            states+=count
            maximum=max(maximum,mx)
            primes.update(ps)
            for p in ps:
                if denom%p:
                    w=L.reduce_filter(lift,p,G.root_minus_one(p))
                    candidates.add(key(p,w))
        if i%8192==0:
            progress(phase="prefix",prefixes=i,lifts=len(seen_lifts),candidates=len(candidates),
                     seconds=round(time.monotonic()-t0,2))
    assert i==2**(2*d-1)
    n_lifts=len(seen_lifts)
    del seen_lifts
    count_cand=len(candidates)
    admitted=[]
    accepted_primitive=[]
    cache={}
    dfa_states=maxdfa=0
    digest=sha256()
    ordered=sorted(candidates)
    del candidates
    for j,packed in enumerate(ordered,1):
        p,w=unpack(packed)
        digest.update((f"{p}:"+",".join(map(str,w))+"\n").encode())
        v,flip=G.primitive(w,p)
        k=key(p,v)
        if k in cache:
            word=cache[k]
        else:
            word,num=syndrome_word(v,p,G.root_minus_one(p))
            dfa_states+=num
            maxdfa=max(maxdfa,num)
            if len(v)<len(w):
                cache[k]=word
            if word is not None:
                G.verify_word(word,v,p,G.root_minus_one(p))
        if word is not None:
            actual=tuple((a,-b if flip else b) for a,b in word)
            G.verify_word(actual,w,p,G.root_minus_one(p))
            admitted.append([p,list(w),len(v)-1,len(word)])
            if len(w)==len(v):
                accepted_primitive.append([p,list(v),len(word)])
        if j%50000==0:
            progress(phase="dfa",tested=j,total=count_cand,admitted=len(admitted),
                     seconds=round(time.monotonic()-t0,2))
    return dict(degree=d,prefixes=i,gaussian_lifts=n_lifts,determinant_norms=dets,
                exception_prefixes=sum(exc.values()),exception_spaces={str(k):v for k,v in exc.items()},
                candidates=count_cand,candidate_sha256=digest.hexdigest(),
                first_residual_primes=sorted(primes),exact_states=states,maximum_residual_norm=maximum,
                syndrome_states_visited=dfa_states,maximum_syndrome_states_visited=maxdfa,
                admitted_count=len(admitted),primitive_admitted=accepted_primitive,admitted=admitted)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--degree",type=int,choices=range(1,10),default=9)
    cli.add_argument("--output",type=Path,required=True)
    args=cli.parse_args()
    d=args.degree
    t0=time.monotonic()
    result=classify(d)
    if d<=8:
        older=json.loads(Path("global_filters.results.json").read_text())["degrees"][d-1]
        for field in ("prefixes","gaussian_lifts","candidates","candidate_sha256","first_residual_primes",
                      "exception_prefixes","exact_states","maximum_residual_norm","admitted",
                      "primitive_admitted","exception_spaces"):
            assert result[field]==older[field],field
    code=["degree9_filters.py","global_filters.py","prefix_filters.py","low_degree.py"]
    report=dict(type="complete",result=result,seconds=time.monotonic()-t0,
                sources={f:sha256(Path(f).read_bytes()).hexdigest() for f in code})
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    progress(phase="complete",degree=d,candidates=result["candidates"],
             primitive=len(result["primitive_admitted"]),admitted=result["admitted_count"],
             seconds=round(time.monotonic()-t0,2))


if __name__=="__main__":
    main()
