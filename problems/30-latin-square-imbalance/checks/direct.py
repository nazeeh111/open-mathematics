"""Finite checks for rigidity when every column uses multiplication."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from mixed import orders,prime


def census(p):
    n = p-1
    perm = list(orders(p))
    cols = [tuple(P[u*r%p] for r in range(1,p)) for P in perm for u in range(1,p)]
    full = (1 << len(cols))-1
    masks = []
    choices = [0]*(n*n)
    for j,C in enumerate(cols):
        mask = 0
        for i,y in enumerate(C):
            choices[i*n+y] |= 1 << j
            mask |= 1 << (i*n+y)
        masks.append(mask)
    live_after = []
    for C in cols:
        forbidden = 0
        for i,y in enumerate(C):
            forbidden |= choices[n*i+y]
        live_after.append(full ^ forbidden)
    counts = Counter()

    def visit(available, free, selected):
        if not free:
            assert len(selected)==n
            labels = [(j//n,j%n+1) for j in selected]
            Z = [(-1)**i*(2*i+1)%p for i in range(p)]
            for y in range(n):
                rows = {(Z[y+int(b<=y)]-Z[b])*pow(4*u,-1,p)%p for b,u in labels}
                assert rows==set(range(1,p))
            shifts = sorted(set(j//n for j in selected))
            counts[len(shifts)] += 1
            if len(shifts)>1:
                moment_test(p,labels)
            return
        if available.bit_count() < n-len(selected):
            return
        smallest = len(cols)+1
        left = free
        while left:
            key = left & -left
            left ^= key
            candidates = available & choices[key.bit_length()-1]
            size = candidates.bit_count()
            if size < smallest:
                smallest,branch = size,candidates
                if not size:
                    return
        while branch:
            bit = branch & -branch
            branch ^= bit
            j = bit.bit_length()-1
            visit(available & live_after[j], free ^ masks[j], selected+[j])

    visit(full,(1<<(n*n))-1,[])
    assert counts[1]==p
    return dict(sorted(counts.items()))


def moment_test(p,labels):
    shifts = sorted(set(b for b,u in labels))
    classes = {b:[pow(4*u,-1,p) for c,u in labels if b==c] for b in shifts}
    Z = [(-1)**i*(2*i+1)%p for i in range(p)]
    m = next(v for v in range(1,p)
             if any(sum(pow(u,v,p) for u in C)%p for C in classes.values()))
    assert m<=min(len(C) for C in classes.values())
    W = {b:sum(pow(u,m,p) for u in C)%p for b,C in classes.items()}
    assert any(sum(W[b]*pow(z-Z[b],m,p) for b in shifts)%p for z in range(p))
    for b,c in zip(shifts,shifts[1:]):
        d = c-b
        assert max(len(classes[b]),len(classes[c]))<=d<=2*m
        for j in range(b,c):
            assert sum(W[t]*pow(Z[j+int(t<=j)]-Z[t],m,p) for t in shifts)%p==0
        assert m<3 or b>shifts[0] or d<2*m
        if d<2*m:
            ratios = [{v*pow(u,-1,p)%p for v in classes[c]} for u in classes[b]]
            assert all(U==ratios[0] for U in ratios)


def gaps():
    cases = 0
    for p in (5,7,11,13,17,19,23,29,31,43,71):
        Z = [(-1)**i*(2*i+1)%p for i in range(p)]
        assert sorted(Z)==list(range(p))
        for b,c in combinations(range(p),2):
            d = c-b
            at = lambda x,y:(x-Z[b])*pow(y-Z[c],-1,p)%p
            S = {1}|{at(Z[j],Z[j]) for j in range(b+1,c)}
            banned = {at(Z[j],Z[j]) for j in range(p) if j<b or j>c}
            assert len(S)==d and S==set(range(1,p))-banned
            if (2*sum(Z[b+1:c])-(d-1)*(Z[b]+Z[c]))%p==0:
                assert (d==1 if d%2 else b+c==p-1)
            if d==3:
                assert at(Z[b+2],Z[b+1])==1
            cases += 1
    for m in range(3,500):
        a,b,c = 0,0,0
        for x in range(1,2*m,2):
            a,b,c = a+x,b+a*x,c+b*x
        assert 6*(Fraction(c,m*m)-Fraction(comb(m,3),m))==(m-2)**2*(m*m-1)
    print("Checked", cases, "gap sets and the coefficient identity through m=499.")


def character_sums():
    # Check the rational autocorrelation identity with every numerator
    # and value of the transformed variable. The count precedes summing
    # against any character and thus verifies the identity for all of them.
    for p in range(3,80,2):
        if not prime(p):
            continue
        sq = {i*i%p for i in range(1,p)}
        def chi(t):
            return 0 if t%p==0 else 1 if t%p in sq else -1
        assert all(sum(chi(x)*chi(x+a) for x in range(p))==-1 for a in range(1,p))
        shifts = Counter()
        for u in range(1,p):
            T = (u+1)**2*pow(4*u,-1,p)%p
            shifts[T] += 1
            count = Counter(x*(x+u+1)*pow(u,-1,p)%p for x in range(p))
            for y in range(p):
                assert count[y]==1+chi(u)*chi(y+T)
        assert max(shifts.values())<=2
    print("Quadratic root counts and character inner products passed through prime 79.")



def gap_algebra():
    # Test the two parity formulas, the reflected progression count
    # and the matching capacities independently of the exact covers.
    for p in (7,11,13,17,19,23,29,31,37,41,53,71):
        Z = [(-1)**i*(2*i+1)%p for i in range(p)]
        for A,B,C in ((0,1,1),(0,1,-1),(1,0,-1),(7,17,23)):
            def term(j,quad):
                z = Z[j]
                g = z-Z[j+1]
                if quad:
                    return -(A*z*z+B*z+C)*pow(2*g,-1,p)%p
                return (A*z+B)*pow(g,-1,p)%p
            assert 4*term(0,False)%p==(A+B)%p
            assert 4*(A-term(p-2,False))%p==(A-B)%p
            for j in range(1,p-1):
                diff=term(j,False)-term(j-1,False)
                assert (4*j*(j+1)*diff-A-B*Z[j])%p==0
                if j>=2:
                    eq = (4*A*(j*j-1)-A-C+(-1)**j*B)%p==0
                    assert eq==(term(j,True)==term(j-2,True))
        for b,c in combinations(range(p),2):
            if c-b<=1:
                continue
            assert (Z[b]+Z[c])%p not in (2,p-2)
            assert {Z[i] for i in range(b)}=={(1+4*t)%p for t in range(-(b//2),(b+1)//2)}
        if p%4==1 and p>=29:
            m=(p-1)//4
            for d in range(m+1,m+4):
                lost = sum((Z[0]+Z[d]-x)%p not in Z[1:d] for x in Z[1:d])
                assert lost>=4
    for k in range(2,200):
        open_cost = sum(min(i,k-i) for i in range(1,k))
        occupied = sum(min(i-1,k-i) for i in range(1,k+1))
        assert open_cost == k*k//4 and open_cost-occupied==k//2
    print("Power sums, matching counts and reflected intervals passed.")


def deletion_words():
    for p in (7, 11, 13, 17, 19, 23, 29, 31):
        squares = {t*t%p for t in range(1,p)}
        Z = [(-1)**j*(2*j+1)%p for j in range(p)]
        keys = set()
        for b in range(p):
            word = [(z-Z[b])%p in squares for z in Z if z != Z[b]]
            assert len(word) == p-1
            keys.add(tuple(bit != word[0] for bit in word))
        assert len(keys) == p

    primes = windows = 0
    for p in range(37, 12300, 2):
        if not prime(p):
            continue
        width = min(64, (p+2)//4)
        mask = (1 << width)-1
        square = bytearray(p)
        for t in range(1, (p+1)//2):
            square[t*t%p] = 1
        code = 0
        codes = set()
        for j in range(1,p):
            code = ((code << 1) | square[j]) & mask
            if j >= width:
                codes.add(min(code, mask-code))
        assert len(codes) == p-width, (p,width,len(codes))
        primes += 1
        windows += p-width
    assert (primes, windows) == (1459, 8331122)
    print("Distinct deletion words through 31.")
    print(primes, "primes above 31 and below 12300,", windows, "Legendre windows.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    for p in (3,5,7,11,13,17,19):
        print("Prime",p,"parameter covers by number of shifts",census(p))
    gaps()
    character_sums()
    gap_algebra()
    deletion_words()
