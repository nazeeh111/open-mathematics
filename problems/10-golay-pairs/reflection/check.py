"""Reflection and displacement tests. All polynomials have low coefficient first."""
import argparse
from collections import Counter
from itertools import product
import json
from math import comb, gcd, prod
from pathlib import Path
import os
import subprocess
import tempfile

if not __debug__:
    raise RuntimeError("Run without Python optimization")

ROOT = Path(__file__).resolve().parent
REC = ROOT / "records"
FILES = {
    "minor": "minor.cpp", "split": "audit/split.cc",
    "series": "series.cpp", "offset": "audit/offset.cc", "aligned": "audit/aligned.cc"
}


def bit(i):
    return 1 << i


def binary(p, length):
    return format(p, f'0{length}b')[::-1]


def rev(p, width):
    return int(binary(p, width), 2)


def val(p):
    assert p
    return (p & -p).bit_length()-1


def indices(p):
    while p:
        yield val(p)
        p &= p-1


def mul(p, q):
    b = 0
    for i in indices(q):
        b ^= p << i
    return b


def div(p, q):
    assert q
    a = 0
    while p.bit_length() >= q.bit_length():
        j = p.bit_length()-q.bit_length()
        a ^= bit(j)
        p ^= q << j
    return a, p


def inverse(p, J):
    x, y, a, b = J, p, 0, 1
    while y:
        q, r = div(x, y)
        x, y, a, b = y, r, b, a ^ mul(q,b)
    if x == 1:
        return div(a, J)[1]
    return None


def recover(m, U, V):
    """Test the original mask requirements using bit operations and ordinary lags."""
    n = 2*m
    N, J = n-1, bit(n)-1
    assert U & V & 1
    assert U ^ rev(U,n) == V ^ rev(V,n) == J
    A, b = U & V, U & ~V
    assert b and V == A | rev(b,n)
    s, t = val(b), n-b.bit_length()
    B, L = b >> s, A.bit_length()-1
    assert 0 < s < m and 0 < t < m and s != t
    assert B.bit_length() == L+1 and L+s+t == N
    assert A.bit_count()+B.bit_count() == m
    for i in range(1,L+1):
        assert ((A & (A >> i)).bit_count()+(B & (B >> i)).bit_count()) % 2 == 0
    assert mul(U,V)^mul(J,A) == bit(N)
    W = A ^ B ^ rev(A^B,L+1)
    return A,B,s,t,L,W


def all_masks(m):
    """For small controls enumerate each first selector. The second is unique."""
    n, N = 2*m, 2*m-1
    J = bit(n)-1
    for j in range(bit(m-1)):
        low = 2*j+1
        U = low | ((rev(low,m)^ (bit(m)-1)) << m)
        inv = inverse(U,J)
        if inv is None:
            continue
        V = div(mul(inv,bit(N)),J)[1]
        if not V & 1:
            V ^= J
        if V ^ rev(V,n) != J or mul(U,V)^mul(J,U&V) != bit(N):
            continue
        yield U,V,recover(m,U,V)


def reflect_hits(m, w, masks):
    for U,V,(_,_,s,t,L,W) in masks:
        if s<t and W.bit_count()==w:
            yield (m,s,t,L,val(W),w,U,V)


def difference_hits(m, k, masks):
    for U,V,(A,B,s,t,L,_) in masks:
        for h in range(-L,L+1):
            p = (A << max(-h,0)) ^ (B << max(h,0))
            if p.bit_count()!=k:
                continue
            yield (m,k,s,t,L,h,p.bit_length()-1-val(p),U,V)


def parse(row, reflection):
    tag,*fields,U,V = row.split()
    x = tuple(map(int,fields))
    m = x[0]
    assert tag=="hit" and len(U)==len(V)==2*m
    U, V = int(U[::-1],2), int(V[::-1],2)
    A,B,s,t,L,W = recover(m,U,V)
    if reflection:
        assert s<t and x == (m,s,t,L,val(W),W.bit_count())
    else:
        h = x[5]
        P = (A << max(-h,0)) ^ (B << max(h,0))
        assert x == (m,P.bit_count(),s,t,L,h,P.bit_length()-1-val(P))
    return x + (U,V)


def check_lags(a,b):
    return all(sum(x*y for row in (a,b) for x,y in zip(row,row[h:])) == 0
               for h in range(1,len(a)))


def blocks(A,B):
    """Recover the radii, intervening delays and symmetric Laurent polynomials."""
    data = []
    while True:
        L = A.bit_length()-1
        assert L>0 and B.bit_length()==L+1 and A&B&1
        H = A^B
        u = val(H)
        assert u>0 and H.bit_length()==L+1-u
        c = B
        f = 0
        for i in range(u+1):
            if c & bit(i):
                f |= bit(i)|bit(2*u-i)
                c ^= (H >> u) << i
        c = B ^ mul(H>>u,f)
        assert not c & (bit(u+1)-1)
        if not c:
            assert L==2*u and H==bit(u)
            data.append((u,0,f))
            return data
        gap = val(c)-u
        data.append((u,gap,f))
        A,B = (H^c)>>u,c>>(u+gap)
        assert A.bit_length()==L+1-2*u-gap


def rotations(a,b):
    """Integral recurrence with cancellation of scalar gcds at each step."""
    x,y = a[:],b[:]
    seq = []
    while len(x)>1:
        p,q = y[0],x[0]
        g = gcd(p,q)
        p,q = p//g,q//g
        assert q>0
        seq.append((p,q))
        x,y = [q*s+p*t for s,t in zip(x,y)], [q*t-p*s for s,t in zip(x,y)]
        assert not y[0] and not x[-1]
        x.pop()
        y.pop(0)
        z = gcd(*(x+y))
        x,y = [s//z for s in x],[t//z for t in y]
    assert x==[1] and y[0] in (-1,1)
    return seq+[(y[0],1)]


def check_signed(m, U, V, signs):
    """Check both the constructed binary rows and the two original splittings."""
    n = 2*m
    A,B,s,t,L,W = recover(m,U,V)
    X0 = [0]*n
    Y0 = [0]*n
    values = iter(signs)
    for j in indices(A):
        X0[j] = next(values)
    for j in indices(B):
        Y0[s+j] = next(values)
    if not check_lags(X0,Y0):
        return False
    C = [a+b for a,b in zip(X0,Y0[::-1])]
    E = [b-a for b,a in zip(Y0,X0[::-1])]
    X,Y = [c+e for c,e in zip(C,E)], [c-e for c,e in zip(C,E)]
    assert set(X+Y) <= {-1,1} and check_lags(X,Y)
    assert [int(x==y) for x,y in zip(X,Y)] == list(map(int,binary(V,n)))
    assert [int(x==y) for x,y in zip(X,Y[::-1])] == list(map(int,binary(U,n)))
    c = [(x+y)//2 for x,y in zip(X,Y)]
    e = [(x-y)//2 for x,y in zip(X,Y)]
    assert [a-b for a,b in zip(c,e[::-1])]==[2*a for a in X0]
    assert [b+a for b,a in zip(e,c[::-1])]==[2*b for b in Y0]
    if X0[0]==-1:
        X0,Y0 = [-x for x in X0],[-y for y in Y0]
    seq = rotations(X0[:L+1],Y0[s:s+L+1])
    r = sum(val(q) for _,q in seq)
    k = len(blocks(A,B))
    assert prod(p*p+q*q for p,q in seq)==m*prod(q*q for _,q in seq)
    assert sum(p%2==q%2==1 for p,q in seq)==2*r
    assert r >= sum(q%2==0 for _,q in seq) >= k
    if m==13:
        assert r==k==3 and W.bit_count()==4
    if m==5:
        assert r==k==1 and W==0
    return True


def controls_short():
    for m in (5,9,13):
        counts=Counter()
        for U,V,(A,B,s,t,L,W) in all_masks(m):
            if s>=t:
                continue
            k = len(blocks(A,B))
            assert k>2 or W.bit_count()==2*(k-1)
            accepted=sum(check_signed(m,U,V,signs) for signs in product((1,-1),repeat=m))
            if accepted:
                counts[s,t,L,W.bit_count()] += accepted
        print('Positive sign counts by s,t,L,reflection weight',m,dict(counts))
        if m==13:
            assert counts=={(3,12,10,4):8}
        if m==9:
            assert not counts
        if m==5:
            assert counts and sum(counts.values())==16


def short():
    counts = json.loads((REC/'short.json').read_text())
    assert set(map(int,counts)) == set(range(5,86,4))
    lines = (REC/'short.txt').read_text().splitlines()
    assert int(lines[0]) == len(lines)-1 == 17
    rows = sorted(parse(line,True) for line in lines[1:])
    assert sorted((m,s) for m,s,*_ in rows) == sorted(
        [(9,3)]+[(4*y+1,1) for y in range(3,22,2)]+[(12*k+5,2) for k in range(1,7)])
    for key,(a,b) in counts.items():
        m = int(key)
        assert a[0] == expected(m,2,'minor',1,m)
        assert a[:2]+[a[4]] == b[:3]
        assert a[-1] == b[-1] == sum(x[0]==m for x in rows)
    for m,s,t,L,w,wt,U,V in rows:
        assert wt==2 and len(blocks(*recover(m,U,V)[:2]))==2
        if s==1:
            y=(m-1)//4
            assert t==3*y+1 and w==2*y-1 and L==5*y-1
            assert U == (bit(m-y)-1) | ((bit(y)-1)<<m)
            triangle(m,U,V,2*y,3*y-1)
        elif s==2:
            assert (U,V)==witness((m-5)//12)
        else:
            assert (m,s,t,L,w)==(9,3,8,6,2)
            assert not any(check_signed(m,U,V,x) for x in product((1,-1),repeat=m))
    return counts,rows


def triangle(m,U,V,x,y):
    A,B,s,t,L,W = recover(m,U,V)
    assert x!=y and x+y==L
    for k,i,j in ((x,0,y),(y,x,0),(L,0,0)):
        assert (A & (A>>k))==bit(i)
        assert (B & (B>>k))==bit(j)


def terminal(U,V):
    A,B,s,t,L,W = recover(85,U,V)
    if W==0:
        assert L==166 and (A^B)==(A^rev(B,L+1))==bit(83)
        return 'one site'
    assert (s,t,L)==(1,64,104)
    assert W==bit(41)|bit(63)
    triangle(85,U,V,42,62)
    return 'triangles'


def witness(k):
    """The family with three aligned differences and eight conflicting lags."""
    T = 12*k
    I = set(range(0,T,12))
    H = I | {j+T+10 for j in I}
    both = {j+b for j in H for b in (0,1,5)}
    a,b = both|{T,T+1,T+2}, both|{T+1,T+3}
    m,L = T+5,2*T+3
    A,B = (sum(bit(i) for i in sites) for sites in (a,b))
    U,V = A^(B<<2), A^(rev(B,L+1)<<4)
    assert recover(m,U,V)==(A,B,2,4,L,bit(T+1)|bit(T+2))
    assert len(blocks(A,B))==2
    P = {i+1 for i in I if i}|{T+1}
    S = {i+5 for i in I}
    table = [
        (1, H|{T,T+1}, H),
        (T-6, S-{5}, S-{5}),
        (T+1, {0,1,T+2}, {0}),
        (T+2, P|{0}, P|{1}),
        (T+3, (I-{0})|{T}, I),
        (T+5, S, S),
        (2*T-6, {5}, {5}),
        (2*T+3, {0}, {0})]
    total=0
    for j,row in enumerate((a,b),1):
        degree=Counter()
        for entry in table:
            r=entry[0]
            assert entry[j]=={x for x in row if x+r in row}
            for i in entry[j]:
                degree[i]+=1
                degree[i+r]+=1
                total+=1
        assert all(not d%2 for d in degree.values())
    assert total==12*k+10
    return U,V


def expected(m,k,kind,first,last):
    N=2*m-1
    if kind in ('minor','split'):
        return sum(comb(max(0,(N-s-t-1)//2-1),k//2)
                   for s in range(1,m) for t in range(s+1,m+1) if N-s-t >= (m-1)//2)
    if kind=='series':
        return sum(comb(d-1,k-2)*min(m-1,N+m+k-d) for d in range(first,last+1))
    if kind=='offset':
        # The palindromes have their central site and (k-3)/2 interior pairs.
        return sum((comb(d-1,k-2)+(0 if d%2 else comb((d-1)//2,(k-3)//2)))//2
                   for d in range(first,last+1))
    assert kind=='aligned'
    return sum(comb(D-t-1,k-2) for D in range(first,last+1) for t in range(1,min(m,D)))


def invoke(exe,args):
    raw = subprocess.run([str(exe),*map(str,args)],capture_output=True,text=True)
    if raw.returncode:
        raise RuntimeError(f'{exe} {args} failed {raw.returncode}\n{raw.stderr[-1200:]}')
    *rows,last = raw.stdout.splitlines()
    cols=last.split()
    assert cols[0]=='summary'
    if exe.name in ('minor','split'):
        assert cols[2:3]==['polys']
        summary=list(map(int,cols[1::2]))
    else:
        summary=list(map(int,cols[1:]))
    assert summary[-1]==len(rows)
    return sorted(rows),summary


def run_one(exe,m,k):
    kind=exe.name
    reflection=kind in ('minor','split')
    bound=2*m-4 if kind=='aligned' else 3*m+k-2
    args=[m,k] if reflection else [m,k,1,bound]
    rows,summary=invoke(exe,args)
    assert summary[0]==expected(m,k,kind,1,bound)
    assert len(set(rows))==len(rows)
    records=sorted(parse(row,reflection) for row in rows)
    return summary,records


def native(controls,full,portable):
    with tempfile.TemporaryDirectory() as out:
        path=Path(out)
        compiler=os.environ.get('CXX','c++')
        extra=['-DPORTABLE'] if portable else []
        for kind,src in FILES.items():
            subprocess.run([compiler,'-O3','-std=c++17',*extra,str(ROOT/src),'-o',str(path/kind)],check=True)
        if controls:
            for m in (5,9,13,17,25):
                complete=list(all_masks(m)) if m<=17 else None
                for k in (2,4,6):
                    a,rows=run_one(path/'minor',m,k)
                    b,other=run_one(path/'split',m,k)
                    assert rows==other and a[:2]+[a[4]]==b[:3]
                    if complete is not None:
                        assert rows==sorted(reflect_hits(m,k,complete))
                for k in (3,5):
                    if m<=k:
                        continue
                    a,rows=run_one(path/'series',m,k)
                    b,left=run_one(path/'aligned',m,k)
                    c,right=run_one(path/'offset',m,k)
                    assert rows==sorted(left+right)
                    if complete is not None:
                        assert rows==sorted(difference_hits(m,k,complete))
                print('Controls passed at half-length',m,flush=True)
        if full:
            totals=stored()
            study,listed=short()
            for kind in FILES:
                reflection=kind in ('minor','split')
                for k in ((2,4) if reflection else (3,5)):
                    counts,rows=run_one(path/kind,85,k)
                    assert counts==totals[kind][str(k)], (counts,totals[kind][str(k)])
                    assert rows==saved_rows(kind,k)
                    print('Rebuilt',kind,k,counts,flush=True)
                if reflection:
                    for m in range(5,86,4):
                        if m<85:
                            counts,rows=run_one(path/kind,m,2)
                        else:
                            counts,rows=totals[kind]['2'],saved_rows(kind,2)
                        assert counts==study[str(m)][int(kind=='split')]
                        assert rows==[x for x in listed if x[0]==m]
                    print('Two-term study passed',kind,flush=True)


def saved_rows(kind,k):
    reflection=kind in ('minor','split')
    name=('reflection' if reflection else 'difference')+str(k)+'.txt'
    content=(REC/name).read_text().splitlines()
    assert content[0]==str(len(content)-1) and len(set(content))==len(content)
    rows=sorted(parse(q,reflection) for q in content[1:])
    if kind=='aligned':
        return [x for x in rows if x[5]==0]
    if kind=='offset':
        return [x for x in rows if x[5]!=0]
    return rows


def stored():
    totals=json.loads((REC/'totals.json').read_text())
    for kind in FILES:
        assert set(totals[kind])==({'2','4'} if kind in ('minor','split') else {'3','5'})
        for weight,summary in totals[kind].items():
            k=int(weight)
            last=166 if kind=='aligned' else 253+k
            assert summary[0]==expected(85,k,kind,1,last)
            assert summary[-1]==len(saved_rows(kind,k))
    for k in ('2','4'):
        x,y=totals['minor'][k],totals['split'][k]
        assert x[:2]+[x[4]]==y[:3]
    return totals


def saved():
    totals=stored()
    a=saved_rows('minor',2)
    b=saved_rows('series',5)
    assert len(a)==1 and len(b)==5
    assert not saved_rows('minor',4) and not saved_rows('series',3)
    assert a[0][-2:]==next(x[-2:] for x in b if x[5]==0)
    classes=Counter(terminal(x[-2],x[-1]) for x in a+b)
    assert classes=={'triangles':2,'one site':4}
    assert {x[5] for x in b}=={-4,0,4}
    study,listed=short()
    assert a==[x for x in listed if x[0]==85]
    assert [totals[q]['2'] for q in ('minor','split')]==study['85']
    for k in range(1,21):
        witness(k)
    print('Domain counts and terminal tests',classes)
    return totals


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode',choices=('saved','controls','full'),default='full')
    parser.add_argument('--portable',action='store_true')
    options=parser.parse_args()
    saved()
    if options.mode!='saved':
        controls_short()
        native(True,options.mode=='full',options.portable)
    print('Verified',options.mode)
