"""Sign triples in Legendre pairs. Run with Python 3.10+ and assertions enabled."""
from math import isqrt

if not __debug__:
    raise SystemExit("Enable Python assertions.")


def parameters(m):
    p = (9*m+1)//2
    assert m%8 == 5
    for n in (m,p):
        assert n > 1 and all(n%d for d in range(2,isqrt(n)+1))
    assert {pow(-p,i,m) for i in range(m-1)} == set(range(1,m))
    return p


def lags(a,b):
    # Independent signed products and intersections of negative supports.
    n = len(a)
    assert len(b)==n and set(a+b)=={-1,1}
    assert sum(a)==sum(b)==1
    neg = [{j for j,s in enumerate(x) if s<0} for x in (a,b)]
    counts = [0]*n
    for z in neg:
        for i in z:
            for j in z:
                counts[(i-j)%n] += 1
    out = [sum(x[i]*x[(i+s)%n] for x in (a,b) for i in range(n))
           for s in range(n)]
    assert out == [2*n-4*(n-1)+4*c for c in counts]
    return out


def compress(x,d):
    assert len(x)%d==0
    return [sum(x[j::d]) for j in range(d)]


def counts(a,b):
    k = len(a)//3
    answer = []
    for sig in (1,-1):
        z = [x+sig*y for x,y in zip(a,b,strict=True)]
        answer.append([sum(len(set(z[i::k]))!=1 for i in range(t,k,3))
                       for t in range(3)])
    return answer


def all_alignments(a,b):
    # Count directly. Also compare the two differences from the third
    # entry of each triple, which determine the Eisenstein coefficient.
    n = len(a)
    k = n//3
    def differences(x,step):
        return [(x[i]-x[(i+2*step)%n],
                 x[(i+step)%n]-x[(i+2*step)%n]) for i in range(n)]
    first = differences(a,k)
    results = {}
    for d in (1,-1):
        second = differences(b,d*k)
        for h in range(n):
            p = counts(a,[b[(d*i+h)%n] for i in range(n)])
            q = [[0]*3,[0]*3]
            for i,(x,y) in enumerate(first[:k]):
                u,v = second[(d*i+h)%n]
                q[0][i%3] += (x,y)!=(-u,-v)
                q[1][i%3] += (x,y)!=(u,v)
            assert p==q
            results[d,h] = max(map(min,p))
    return results


def small():
    # At 45 a set bit indicates a negative entry. At 117 these are
    # positive supports derived from the first example in Kotsireas and
    # Koutschan, arXiv:2101.03116v3, section 4.1.1, case (I).
    for n,s,M in [(45,-1,(7585321579565,33080443787947)),
                  (117,1,(0x17182e8d00656df9bd81f2b1cb699a,
                          0x97e144ee3f64875d4f5b7091c62a4))]:
        a,b = [[s*(2*((v>>i)&1)-1) for i in range(n)] for v in M]
        assert lags(a,b)==[2*n]+[-2]*(n-1)
        report = all_alignments(a,b)
        assert len(report)==2*n
        print('Legendre pair',n,'alignments',len(report),'minimum',min(report.values()))
        if n==117:
            assert min(report.values())==8
            assert counts(a,[b[(3-i)%117] for i in range(n)])==[[8,9,9],[11,10,7]]
            continue
        assert min(report.values())==3
        # Flip opposite constant triples. The new pair is still balanced.
        v = b.copy()
        assert b[2::15]==[1]*3 and b[11::15]==[-1]*3
        v[2::15],v[11::15] = b[11::15],b[2::15]
        c = lags(a,v)
        assert (c[15],c[1])==(-2,6)
        assert all(c[t]==c[t+15] for t in range(1,15))
        assert all((v[i]-b[i])==(v[i+15]-b[i+15]) for i in range(30))
        assert min(all_alignments(a,v).values())>0
        print('Two-test example at 45. Lag 15 and lag 1',c[15],c[1])


def examples333():
    # A label (s,l) encodes three signs, all s except at l.
    # The label l=-1 denotes a constant triple.
    def mixed(t,r):
        return [(s,i) for i in range(3) for s in (1,-1)
                for _ in range(max(0,t[i]*s)+(r if i==0 else 0))]
    def fill(t,r,w):
        row = mixed(t,r)
        k = 37-len(row)
        assert (k+w)%2==0
        return row+[(s,-1) for s in (1,-1) for _ in range((k+w*s)//2)]
    a,b = [0]*333,[0]*333
    same = mixed((1,5,5),13)
    opposite = mixed((-3,1,1),16)
    data = [(0,fill((-1,-2,0),0,-2),fill((10,0,0),3,-7)),
            (1,same,same),(-1,opposite,[(-s,l) for s,l in opposite])]
    def site(r,j):
        return (37*r+297*j)%333
    for t,x,y in data:
        for row,out in ((x,a),(y,b)):
            assert len(row)==37
            for j,(s,k) in enumerate(row):
                for l in range(3):
                    out[site(t+3*l,j)]=-s if k==l else s
    v = b.copy()
    for j in (0,14):
        for l in range(3):
            v[site(1+3*l,j)] = b[site(1+3*(l+1),j)]
    return a,b,v


def test333():
    a,b,v = examples333()
    for d in (1,3,9,37,111):
        assert compress(b,d)==compress(v,d)
    assert compress(a,9)==[-3,9,-3,-1,1,-3,-5,1,5]
    assert compress(b,9)==[-17,9,3,3,1,3,3,1,-5]
    x,y = (compress(row,9) for row in (a,b))
    assert [sum(w[i]*w[(i+s)%9] for w in (x,y) for i in range(9))
            for s in range(9)] == [594]+[-74]*8
    for row,first,minimum in ((b,30,0),(v,26,2)):
        q = lags(a,row)
        assert q[111]==q[222]==-2 and q[1]==first
        res = all_alignments(a,row)
        assert len(res)==666 and min(res.values())==res[1,0]==minimum
        print('Nonexample 333. Lag 1, counts, minimum',first,counts(a,row),minimum)


def main():
    for m in (5,13,29,37):
        print('Length',9*m,'prime',parameters(m))
    small()
    test333()


if __name__=='__main__':
    main()
