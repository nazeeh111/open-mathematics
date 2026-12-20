def span(rows):
    s={0}
    for y in rows:
        s|={x^y for x in s}
    return set(s)
def masks(n):
    return [sum(3<<(2*i) for i in range(n) if b>>i&1) for b in range(1<<n)]
def swap(x):
    return ((x&0x55555555)<<1)|((x&0xaaaaaaaa)>>1)
def evals(x,rows):
    return sum(((swap(x)&w).bit_count()&1)<<j for j,w in enumerate(rows))
def Q(x):
    return ((x|x>>1)&0x55555555).bit_count()&1
def pairs(x,n):
    return ''.join(str((x>>(2*i))&3) for i in range(n))
def partitions(n):
    pp=[()]
    for i in range(n):
        t=3<<(2*i)
        pp=[p+(t,) for p in pp]+[p[:j]+(p[j]|t,)+p[j+1:] for p in pp for j in range(len(p))]
    return pp
def affine(n,rows,W,q):
    solutions={}
    for M in masks(n):
        radical=[y for y in W if evals(y&M,rows)==0]
        image={evals(x&M,rows):x for x in (q^w for w in W)}
        expected={h for h in range(len(W)) if all(((idx&h).bit_count()&1)==(swap(q)&y&M).bit_count()%2 for idx,y in enumerate(map(lambda t:tomatrix(t,rows), range(len(W)))) if y in radical)}
        assert expected==set(image)
        solutions.update({h:(M,x) for h,x in image.items()})
    return solutions
def tomatrix(t,rows):
    x=0
    for i,w in enumerate(rows):
        if t>>i&1: x^=w
    return x
def single(n,rows,verbose=False):
    W=span(rows)
    assert len(W)==2**(n-1) and all(evals(x,rows)==0 for x in W)
    m=n//2
    MM=masks(n)
    ranks={M:len({x&M for x in W}).bit_length()-1 for M in MM}
    first=[next(x for x in W if x and not x&M) for M in MM if M.bit_count()==n-2 and ranks[M]==n-2]
    if span(first)!=W:return
    costs=[sum(ranks[M]//2 for M in P) for P in partitions(n) if len(P)>1]
    if min(costs)<=m-1:return
    U={x for x in range(1<<(2*n)) if evals(x,rows)==0}
    sec=[(M,next(x for x in U if x and x&M==x)) for M in MM if M.bit_count()==n and ranks[M]==n-1]
    assert span({z for M,z in sec})==U
    for M,z in sec:
        v=next(x for x in W if x&M==z)
        assert sum(1 for x in W if x&M==z)==1
        total=0
        for i in range(n):
            J=3<<(2*i)
            if z&J:
                ws=[x for x in W if x and x&(M^J)==0]
                assert len(ws)==1 and ws[0]&J==z&J
                total^=ws[0]
        assert total==v
    if not verbose and not any(Q(z) for M,z in sec if z not in W):return
    print('rows',list(map(lambda x:pairs(x,n),rows)),'first',len(first),'second',len(sec),'min proper partition cost',min(costs))
    reps=[]
    for q in sorted(U):
        if any(q^r in W for r in reps): continue
        reps.append(q)
    hQ=sum(Q(w)<<i for i,w in enumerate(rows))
    solutions={q:affine(n,rows,W,q) for q in reps}
    for h in range(len(W)):
        failures=[q for q in reps if h not in solutions[q]]
        assert len(failures)<=1
        if failures:
            q=failures[0]
            assert all(Q(z)^((swap(q)&z).bit_count()%2) for M,z in sec)
            if h==hQ: assert all(not Q(z) and z^q not in W for M,z in sec if z not in W)
    for M,z in sec:
        if z in W or (not verbose and not Q(z)):continue
        rep=next(r for r in reps if z^r in W)
        X,x=solutions[rep][hQ]
        assert z^x in W and evals(x&X,rows)==hQ
        print('q+x coordinates', next(t for t in range(len(W)) if tomatrix(t,rows)==z^x)); print('hQ',list(map(Q,rows)),'I',pairs(M,n),'q=z',pairs(z,n),'Qz',Q(z),'X',pairs(X,n),'x',pairs(x,n),'q+x',pairs(z^x,n))
        break
    return True
rows4=[(0)|(1<<2)|(1<<4)|(3<<6),1|(0<<2)|(2<<4)|(1<<6),2|(2<<2)|(0<<4)|(2<<6)]
assert single(4,rows4,True)
rows6=[sum(int(s)<<(2*i) for i,s in enumerate(t)) for t in ('330202','001022','020120','302232','102001')]
assert single(6,rows6)
