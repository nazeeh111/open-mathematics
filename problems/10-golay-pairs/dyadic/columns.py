"""Finite tests for the arbitrary even multiplicity product theorem.
Run python3 columns.py under normal assertions. All bit strings use site zero at bit zero.
No other files read. No imported project code or external packages.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from time import monotonic

if not __debug__:
    raise AssertionError("enable assertions")

def mask(length):
    return (1 << length)-1

def sites(bits):
    while bits:
        bit = bits & -bits
        bits ^= bit
        yield bit.bit_length()-1

def mirrors(n):
    for choices in product(*[(i, n-1-i) for i in range(n//2)]):
        yield sum(1 << i for i in choices)

def gcd(u,v):
    while v:
        if u.bit_length() >= v.bit_length():
            u ^= v << (u.bit_length()-v.bit_length())
        else:
            u,v=v,u
    return u

def span_kernel(cols, goal=0):
    """Return one preimage of goal and basis of column dependencies over F2."""
    pivots={}
    kernel=[]
    for i,z in enumerate(cols):
        op = 1 << i
        while z:
            k = z.bit_length()
            if k not in pivots:
                pivots[k]=(z,op)
                break
            z ^= pivots[k][0]
            op ^= pivots[k][1]
        else:
            kernel.append(op)
    base=0
    while goal:
        if goal.bit_length() not in pivots:
            return None, kernel
        z,op = pivots[goal.bit_length()]
        base ^= op
        goal ^= z
    return base,kernel

def coset(base,basis):
    """One-bit transitions in Gray-code order."""
    if base is None:
        return
    yield base
    for step in range(1,1<<len(basis)):
        base ^= basis[(step & -step).bit_length()-1]
        yield base

def find_T(S,n):
    """Solve the necessary F2 product and mirror equations for all T."""
    J = mask(n)
    cols = [(S ^ (J if (S>>i)&1 else 0))<<i for i in range(n)]
    rhs=0
    for c in cols[:n//2]:
        rhs ^= c
    # Include the odd-half central term if needed.
    if (n//2)%2:
        rhs ^= 1 << (n-1)
    base,kernel = span_kernel([cols[i] ^ cols[n-1-i] for i in range(n//2)],rhs)
    def expand(z):
        return sum((1<<i)|(1<<(n-1-i)) for i in sites(z))
    if base is None:
        return
    yield from coset(mask(n//2) ^ expand(base), [expand(b) for b in kernel])

def masks(L,M):
    n = L*M
    for A in mirrors(L):
        if gcd(A, mask(L)) != 1:
            continue
        S = A * (mask(n)//mask(L))
        seen=set()
        for T in find_T(S,n):
            assert T % mask(L)==0
            bits = [T>>(j*L) & mask(L) for j in range(M)]
            assert set(bits)=={0,mask(L)}
            B=sum(1<<j for j,x in enumerate(bits) if x==0)
            assert B not in seen
            seen.add(B)
            yield A, B, S & ~T, S & T
        assert (seen==set(mirrors(M)) if M%2==0 else not seen)

def parity(U,V,n,fix=()):
    """Signs as bits at the occupied sites. For each ordinary lag, exactly half
    of the products in the reduced correlation must be negative. First require
    this count mod 2 by a single system on all signs over F2."""
    cols = dict.fromkeys(sites(U|V),0)
    tests=[]
    rhs = 0
    for d in range(1,n):
        left = (U & (U >> d)) | (V & (V >> d))
        if not left:
            continue
        count = left.bit_count()
        if count & 1:
            return None, [],[]
        half = count//2
        tests.append((d,left,half))
        if half&1:
            rhs |= 1<<d
        for i in sites(left ^ (left<<d)):
            cols[i] |= 1<<d
    for j,pivot in enumerate(fix):
        cols[pivot] |= 1 << (n+j)
    base,kernel = span_kernel(cols.values(),rhs)
    if base is None:
        return None, [],[]
    pos=list(cols)
    def expand(z):
        return sum(1<<pos[i] for i in sites(z))
    # Test the small equations first when they give nontrivial restrictions.
    tests.sort(key=lambda row: row[2])
    return expand(base), [expand(z) for z in kernel], [row for row in tests if row[2]>1]

def diagnostic(L,M):
    t0=monotonic()
    dims=Counter()
    for A,B,U,V in masks(L,M):
        base,kernel,tests=parity(U,V,L*M)
        dims[len(kernel) if base is not None else -1]+=1
    print((L,M),dict(sorted(dims.items())),sum(dims.values()),sum(v*(1<<k) for k,v in dims.items() if k>=0), 'seconds',round(monotonic()-t0,3),flush=True)


def rev(x,n):
    return int(format(x,f"0{n}b")[::-1],2)

def pack(code,n,w):
    # Evaluate a binary row polynomial at 2^w with bit one denoting -1.
    chunks=spread(w)
    signs=0
    offset=0
    while code:
        signs |= chunks[code&255] << offset
        code >>= 8
        offset += 8*w
    return mask(w*n)//mask(w) - 2*signs

@cache
def spread(w):
    return [sum(1 << (i*w) for i in sites(z)) for z in range(256)]

def is_pair(x,y,n):
    # Each absolute off-centre correlation is at most 2n < 2^w.
    # Thus equality at this integer implies all zero lags by reducing
    # successive low digits, even for negative entries.
    w=(2*n).bit_length()
    return (pack(x,n,w)*pack(rev(x,n),n,w) +
            pack(y,n,w)*pack(rev(y,n),n,w) == 2*n << ((n-1)*w))

@cache
def direct_pairs(n):
    """Exhaust all binary rows modulo a single global sign per row.
    Index by the exact integer evaluation of the aperiodic norm.
    No mirror rule, mask, reduction or product assumption is used."""
    w=(2*n).bit_length()
    target = 2*n << ((n-1)*w)
    table=defaultdict(list)
    for x in range(0,1<<n,2):
        table[pack(x,n,w)*pack(rev(x,n),n,w)].append(x)
    out=[]
    for norm, xs in table.items():
        ys=table.get(target-norm,())
        if not ys:
            continue
        for x,y in product(xs,ys):
            for a,b in product((0,mask(n)),repeat=2):
                out.append((x^a,y^b))
    assert len(set(out))==len(out)
    assert all(is_pair(x,y,n) for x,y in out)
    return tuple(out)

def recover(U,V,z,n):
    S=U|V
    x=z | rev(z^V,n)
    y=x ^ mask(n) ^ S
    assert mask(n) ^ x ^ rev(y,n) == V | rev(U,n)
    return x,y

def lift_blocks(bits,L):
    return sum(mask(L) << (L*j) for j in sites(bits))

def forward(L,M):
    # H,K are each signed as x on the indicated parts of A.
    # P,Q have the signs of r on B, B*. At each outer j the H term
    # uses r_j. The K term uses reversed r and is negated on B.
    n=L*M
    outer=[]
    for r,s in direct_pairs(M):
        B=mask(M)^r^s
        outer.append((lift_blocks(B,L),lift_blocks(r,L),lift_blocks(rev(r,M)^B,L)))
    outputs=Counter()
    repeat=mask(n)//mask(L)
    for x,y in direct_pairs(L):
        A=mask(L)^x^y
        T=mask(L)^x^rev(y,L)
        assert gcd(A,mask(L))==1
        H=(A&~T)*repeat
        K=(A&T)*repeat
        Z=(A&x)*repeat
        for B,r,t in outer:
            U=(H|K)&B
            V=(H|K)&~B
            z=Z^(r&H)^(t&K)
            outputs[recover(U,V,z,n)] += 1
    assert all(v==4 for v in outputs.values())
    assert len(outputs)*4==len(direct_pairs(L))*len(direct_pairs(M))
    return outputs

@cache
def axes(d):
    F=mask(1<<d)
    return F, [F//((1<<(1<<r))+1) << (1<<r) for r in range(d)]

def filter_signs(base,basis,tests,n):
    """Bit-sliced exact counts over the affine parity space. Once few
    assignments survive, use the ordinary scalar tests for all lags."""
    d=len(basis)
    assert d<=20
    active,params=axes(d)
    neg=[0]*n
    for i in sites(base):
        neg[i]=active
    for b,var in zip(basis,params):
        for i in sites(b):
            neg[i] ^= var
    for shift,left,target in tests:
        if active.bit_count()<=96:
            break
        digits=[]
        for i in sites(left):
            carry=neg[i]^neg[i+shift]
            j=0
            while carry and j<len(digits):
                digits[j],carry=digits[j]^carry,digits[j]&carry
                j+=1
            if carry:
                digits.append(carry)
        if target.bit_length()>len(digits):
            return
        for j,v in enumerate(digits):
            active &= v if target>>j&1 else ~v
        if not active:
            return
    for word in sites(active):
        z=base
        for j in sites(word):
            z ^= basis[j]
        if all(((z ^ (z>>d))&left).bit_count()==half for d,left,half in tests):
            yield z

def enumerate_signs(U,V,n,stats):
    # Remove independent sign flips on E,F and (-1)^i modulation,
    # when independent, then restore all sign choices. Unit masks of width 10
    # here contain both parities, so the three anchors are independent.
    odd=(2*mask(n))//3
    u=next(sites(U))
    v=next(sites(V))
    anchors=[u,v]
    sym=[U,V]
    for col,first in [(U,u),(V,v)]:
        extra=col & (odd if first%2==0 else ~odd)
        if extra:
            anchors.append(next(sites(extra)))
            sym.append(odd & (U|V))
            break
    base,ks,tests=parity(U,V,n,anchors)
    if base is None:
        stats['no parity']+=1
        return
    stats['parity assignments']+=1 << (len(ks)+len(sym))
    for z in filter_signs(base,ks,tests,n):
        for zz in coset(z,sym):
            x,y=recover(U,V,zz,n)
            assert is_pair(x,y,n)
            yield x,y

@cache
def mult_lag_possible(B,M):
    # Parity equations at lags dL are the same as those on B and B*
    # using XOR of the k column signs in each block. k is odd.
    return parity(B,mask(M)^B,M)[0] is not None

def shiftable(B,M):
    # This comparison is over ordinary integers, with no cyclic wrap.
    C=mask(M)^B
    if not B&1:
        B,C=C,B
    w=next(sites(C))
    if (B<<w)!=C:
        return False
    assert M%(2*w)==0
    assert B==sum(mask(w)<<j for j in range(0,M,2*w))
    return True

def restore(A,B,L,M,small):
    """For equal alternating runs of width w the supports differ by a shift.
    Align and delete the common gap of width wL after each occupied run.
    A lag 2wL*h+e has unique run difference h and inner difference |e|<wL.
    Thus the compressed signed rows are complementary (several original
    lags can merge, all zero). They can be used as C,D on the compressed
    agreement set. Exhaust the compressed binary pairs without the theorem,
    lift, and test the full original aperiodic condition anew."""
    n=L*M
    js=list(sites(B))
    ts=list(sites(mask(M)^B))
    U=sum(A<<(L*j) for j in js)
    V=sum(A<<(L*j) for j in ts)
    for x,y in small[A]:
        r=rev(x,n//2)
        z=sum(((x>>(L*k))&A) << (L*j) for k,j in enumerate(js))
        z|=sum(((r>>(L*k))&A) << (L*t) for k,t in enumerate(ts))
        X,Y=recover(U,V,z,n)
        if is_pair(X,Y,n):
            yield X,Y

def backward(L,M,small=None):
    n=L*M
    byA=defaultdict(set)
    stats=Counter()
    start=monotonic()
    for A,B,U,V in masks(L,M):
        stats['all masks']+=1
        if not mult_lag_possible(B,M):
            stats['rejected by multiple lags']+=1
            continue
        if small is not None and shiftable(B,M):
            stats['shiftable masks']+=1
            stats['compressed candidates']+=len(small[A])
            candidates=restore(A,B,L,M,small)
            group='shiftable outputs'
        else:
            stats['ordinary masks']+=1
            candidates=enumerate_signs(U,V,n,stats)
            group='ordinary outputs'
        for xy in candidates:
            assert xy not in byA[A]
            byA[A].add(xy)
            stats[group]+=1
    print('backward',L,M,dict(stats),'seconds',round(monotonic()-start,3),flush=True)
    return byA

def compare(L,M,small=None):
    before=monotonic()
    expected=forward(L,M)
    print('direct factor counts',L,M,len(direct_pairs(L)),len(direct_pairs(M)),
          'distinct outputs',len(expected),'preimage counts',dict(Counter(expected.values())),
          'seconds',round(monotonic()-before,3),flush=True)
    byA=backward(L,M,small)
    outputs=set().union(*byA.values())
    assert outputs==set(expected)
    if L==10:
        assert len(outputs)=={4:1024,6:0,10:4096,12:0,20:34816}[M]
    print('exact set equality',L,M,len(outputs),flush=True)
    return byA

def audit_counts():
    for m in (4,6,10,12,20):
        small=cache_small[m//2] if m in (12,20) else None
        cache_small[m]=compare(10,m,small)

cache_small={}

if __name__=="__main__":
    audit_counts()
