"""Finite test of the specialization formula over the four-element field."""
from itertools import product, combinations_with_replacement
from hashlib import sha256
from functools import cache
from pathlib import Path
import sys
import json


def require(ok, why):
    if not ok:
        raise ValueError(why)


# Encode r+s*a by r+2s for a^2=a+1. The additive operation is xor.
mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
inv = (0,1,3,2)


def spaces(n):
    # Extend by all vectors perpendicular to the current subspace.
    have = {frozenset((0,))}
    swap = lambda x: ((x & 0x55)<<1) | ((x & 0xaa)>>1)
    for _ in range(n):
        ext = set()
        for L in have:
            for w in range(1<<(2*n)):
                if w not in L and all((swap(w)&x).bit_count()%2==0 for x in L):
                    ext.add(L | {x^w for x in L})
        have = ext
    return sorted(tuple(sorted(L)) for L in have)


def quotient(n,L):
    # One representative per binary coset.
    return [x for x in range(1<<(2*n)) if min(x^u for u in L)==x]


def component(n,a,b):
    return tuple(((a>>i)&1)+2*((b>>i)&1) for i in range(2*n))


@cache
def monomials(n):
    return [m for k in range(n+1) for m in combinations_with_replacement(range(2*n),k)]


def top(n,L):
    ret = []
    for m in monomials(n):
        ret.append(sum(all(x>>i&1 for i in m) for x in L)%2)
    return ret


def group(n,z):
    # A denominator contributes just one of the two equal nonzero entries.
    den = []
    for i in range(0,2*n,2):
        a,b = z[i:i+2]
        require(a==b or not (a and b),"incompatible")
        if a or b:
            den.append(i if a else i+1)
    return n-len(den),den


@cache
def terms(n,z,v):
    s,den = group(n,z)
    # R(t) = reciprocal of the product of the nonvanishing amplitudes.
    R = [1]+[0]*s
    for i in den:
        for j in range(s+1):
            R[j] = mul[inv[z[i]]][R[j] ^ (R[j-1] if j and v>>i&1 else 0)]
    # Build the coefficients of R(t) times each monomial by its prefixes.
    series = {():R}
    ret = []
    for m in monomials(n):
        if m:
            q = series[m[:-1]]
            i = m[-1]
            series[m] = [mul[z[i]][q[j]] ^ (q[j-1] if j and v>>i&1 else 0)
                         for j in range(s+1)]
        ret.append(series[m][s])
    return tuple(ret)


def verify(n,L):
    reps = quotient(n,L)
    expect = top(n,L)
    choices = []
    for D in product((1,2,3),repeat=n):
        def van(x):
            return all((d & (x>>(2*i))).bit_count()%2==0 for i,d in enumerate(D))
        if any(van(x) for x in L[1:]):
            continue
        choices.append({a:next(a^x for x in L if van(a^x)) for a in reps})
    require(choices,"empty transversal list")
    count = [0,0]
    for a,b in product(reps,repeat=2):
        Z = {(p[a],p[b]) for p in choices}
        actual = [0]*len(expect)
        singular = False
        for p,q in Z:
            z = component(n,p,q)
            s,den = group(n,z)
            singular |= s>0
            H = [v for v in L if all(not (v>>(i//2*2)&3) or
                   (v>>(i//2*2)&3)==((p|q)>>(i//2*2)&3) for i in den)]
            require(len(H)==1<<s,"direction dimension")
            for v in H:
                actual = [x^y for x,y in zip(actual,terms(n,z,v))]
        require(actual==expect,("coefficient mismatch",n,L,a,b))
        count[singular] += 1
    return count


def main():
    dest = Path(sys.argv[1])/sha256(Path(__file__).read_bytes()).hexdigest()[:20]
    dest.mkdir(parents=True,exist_ok=True)
    for n in range(4):
        seq = spaces(n)
        require(len(seq)==(1,3,15,135)[n],"Lagrangian count")
        generic = special = 0
        for j,L in enumerate(seq):
            f = dest/f"{n}-{j}.json"
            if f.exists():
                d = json.loads(f.read_bytes())
                require(d[0]==list(L),"inconsistent checkpoint")
                x,y = d[1]
            else:
                x,y = verify(n,L)
                t = f.with_suffix(".tmp")
                t.write_text(json.dumps([L,[x,y]]))
                t.replace(f)
            require(x+y==4**n,"coset count")
            generic += x
            special += y
        print(n,len(seq),generic,special,len(monomials(n))*(generic+special),flush=True)
        terms.cache_clear()


if __name__=="__main__":
    main()
