"""Coarse necessary condition for complementary fourth powers."""
from itertools import product as cartesian
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here),str(here.parent)]
from central_control import mirror_base_flips, vectors
from count164 import factors_squarefree
from even_factors import gcd, quotient
from golay_support import product

def mod(x,m):
    while x.bit_length() >= m.bit_length():
        x ^= m << (x.bit_length()-m.bit_length())
    return x

def bases(p,f,e,extra=1):
    j=(1<<(4*p))-1
    d=product([1,3,5][e],product(product(f,f),product(f,f)))
    d=product(d,extra)
    b,fs=mirror_base_flips(quotient(j,d))
    return product(d,b),[product(d,x) for x in fs]

def signature_family(p,f,e,extra=1):
    b,fs=bases(p,f,e,extra)
    signatures={mod(b,255)}
    for x in fs:
        r=mod(x,255)
        signatures |= {v^r for v in signatures}
    return {v: (1<<len(fs))//len(signatures) for v in signatures if mod(v, [0,5,15][e])}

def test(p):
    f,g=sorted(factors_squarefree((1<<p)-1))
    j=(1<<(4*p))-1
    for a,b in ((f,g),(g,f)):
        S=signature_family(p,a,2)
        T=signature_family(p,b,1)
        good=set()
        for s,t in cartesian(S,T):
            v=mod(s,17)&mod(t,17)
            if not mod(product(s,t)^product(j,v),255):good.add((s,t))
        if p==17:
            sbase,sflips=bases(p,a,2)
            tbase,tflips=bases(p,b,1)
            ss=list(vectors(sbase,sflips))
            tt=list(vectors(tbase,tflips))
            checked_pairs=0
            for i,s in enumerate(ss[::257]):
                # Test the cyclic orthogonality fingerprint against actual masks.
                t=tt[(i*739+1233)%len(tt)]
                assert mod(s&t,17)==mod(s,17)&mod(t,17)
                if i%8==0:
                    for t in tt[:16]:
                        if product(s,t)==product(j,s&t) and mod(s,15) and mod(t,5):
                            assert (mod(s,255),mod(t,255)) in good
                            checked_pairs+=1
            print("sampled exact pairs:", checked_pairs)
        print(p,hex(a),len(S),len(T),len(good),len({s for s,t in good}),len({t for s,t in good}))
        accepted={s for s,t in good}
        excluded=signature_family(p,a,2,b)
        exact={s:S[s]-excluded.get(s,0) for s in S}
        print(sorted(S), sorted(T), sorted(good), exact)
        print('exact first masks before and after coarse sieve:',sum(exact.values()),
              sum(exact[s] for s in accepted))
for p in (41,17):
    test(p)
