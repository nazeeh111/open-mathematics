"""An independent sign calculation for one mask from the order-18 search."""
from math import gcd
import check_pair

N = 333
ALL = (1 << N) - 1
K = sorted({pow(10,i,N)*pow(112,j,N)%N for i in range(3) for j in range(3)})


def bit(x,i):
    return x >> (i%N) & 1


def rotate(word,k):
    return ((word << k) & ALL) | (word >> (N-k))


def decode(bits):
    sites = set(range(1,N))
    pos = 0
    result = 0
    while sites:
        i = min(sites)
        orb = {s*k*i%N for k in K for s in (1,-1)}
        assert orb <= sites
        sites -= orb
        if bits>>pos & 1:
            result += sum(1<<j for j in orb)
        pos += 1
    assert len(K)==9 and pos==32 and bits>>pos==0
    return result


def errors(a,b):
    # Use actual sign sums and correlations to measure all changes modulo two.
    u,v = (N-2*x.bit_count() for x in [a,b])
    z = [u+v-2,u-v]
    for s in range(1,167):
        diff = (a^rotate(a,s)).bit_count() + (b^rotate(b,s)).bit_count()
        z.append(2*N-2*diff+2)
    assert all(t%8==0 for t in z)
    return sum(((t//8)&1)<<i for i,t in enumerate(z))


def solutions(moves,target):
    # Column elimination tracking the actual words that produce each column.
    pivots = {}
    kernel = []
    for col,v in moves:
        while col:
            k = col.bit_length()
            if k not in pivots:
                pivots[k] = (col,v)
                break
            x,y = pivots[k]
            col,v = col^x,v^y
        if not col:
            kernel.append(v)
    assert len(kernel)==4
    a = 0
    while target:
        x,y = pivots[target.bit_length()]
        target,a = target^x,a^y
    result = [a]
    for step in kernel:
        result += [z^step for z in result]
    assert len(set(result))==16
    return result


def transform(a,h):
    return sum(bit(a,i) << (i*h%N) for i in range(N))


def affine_trivial(a):
    assert a.bit_count()==166
    moment = sum(i*(1-2*bit(a,i)) for i in range(N))%N
    b = rotate(a,N-moment)
    return all(transform(b,i)!=b for i in range(2,N) if gcd(i,N)==1)


def verify():
    d,e = decode(2715701962),decode(1576798541)
    q = 0
    for i in range(N):
        if bit(d,i):
            q ^= rotate(e,i)
    assert q == ALL^1
    classes = [[i for i in range(1,167) if (bit(d,i)+2*bit(e,i))==c] for c in range(4)]
    omit = {max(x) for x in classes[1:] if x}
    start = (len(classes[0])%2) + sum(bit(d^e,i) << (N-i) for i in range(1,167))
    sig = errors(start,start^d)
    moves = []
    for i in range(1,167):
        if i in omit:
            continue
        flip = (1<<i) + (1<<(N-i))
        x = start^flip
        moves.append((errors(x,x^d)^sig,flip))
    fixed = balanced = 0
    sample = 0x492f535f7f00a11914befc7a66a5188561c0a67fe1
    found = False
    for v in solutions(moves,sig):
        p = start^v
        assert not errors(p,p^d)
        assert all(bit(p,i)^bit(p^d,-i)==bit(e,i) for i in range(N))
        unshifted = all(transform(p,h)==p for h in K)
        fixed += unshifted
        if p.bit_count()!=166 or (p^d).bit_count()!=166:
            continue
        balanced += 1
        assert not unshifted and affine_trivial(p) and affine_trivial(p^d)
        data = [[1-2*bit(a,i) for i in range(N)] for a in [p,p^d]]
        report = check_pair.check(data)
        assert report['sums']==[1,1] and report['failed_lags']
        if p % (1<<167)==sample:
            found = True
            average = 0
            for h in K:
                average ^= transform(p,h)
            assert errors(average,average^d)==0
            assert (average.bit_count(),(average^d).bit_count())==(182,134)
            assert report['correlations'][1]==-18
    assert found and fixed==1 and balanced==9
    print('Order-18 mask control: 16 normalized, 1 invariant, 9 balanced, 0 solutions')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    verify()
