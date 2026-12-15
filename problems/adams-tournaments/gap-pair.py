"""Exact certificate and labelled constructions for the two score-gap examples.

The sign assertions are on the rational bounds for the limiting constants.
There is no assertion about the order at which the asymptotic signs start.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse

if not __debug__:
    raise RuntimeError("Enable Python assertions")

I = range(7)
S = (31, 12, 1, 12, 12, 1, 31)
Q = (102, 76, 88, 49, 35, 70, 24)
TREE = ((5, 1), (1, 2), (1, 3), (3, 0), (3, 4), (6, 3))
PATCH = {(1, 6): 12, (6, 4): 12, (4, 1): 31}
A = [
    (731615480245, 1267850805669, 1255436320807, 718673092594,
     653022661019, 1255147451617, 1795881164264),
    (762748811438, 1251559158836, 1183260526801, 735312598573,
     713654367635, 1301378291577, 1643164190052)]
B = [
    (1798535985345, 1269725048305, 1257002915097, 653988013494,
     719735495004, 1257292211317, 732697015171),
    (1711730237678, 1073033728439, 1232834881936, 698793112443,
     795198304840, 1199515226145, 764896985672)]
SCALE = 10**12
EPS = F(1, 10**12)


def bit(i):
    return 1 << i


def arc(i, j):
    return (Q[i] >> j) & 1


def quotient(variant):
    m = [[F(2*arc(i, j) + (i == j)) for j in I] for i in I]
    if variant:
        for (i, j), h in PATCH.items():
            assert F(h, 62)*S[i]*S[j] == 72
            m[i][j] -= F(2*h, 62)
            m[j][i] += F(2*h, 62)
    return m


def finite_identity():
    assert sum(S) == 100 and all(not arc(i,i) for i in I)
    assert all(arc(i,j)+arc(j,i)==1 for i,j in combinations(I,2))
    assert all(arc(i,j) and (i,j) not in PATCH for i,j in TREE)
    assert all(arc(i,j) for i,j in PATCH)
    for u in range(1,127):
        assert any(((u>>i)^(u>>j))&1 for i,j in TREE)
    mod = [u for u in range(1,127) if u.bit_count()>1 and
           all(Q[i]&u in (0,u) for i in I if not (u>>i)&1)]
    assert mod == [33,68]
    print("proper nonsingleton supports", *mod)
    for variant in range(2):
        m = quotient(variant)
        h = [sum(m[i][j]*S[j] for j in I) for i in I]
        assert h == [121,100,111,100,100,89,79]
        assert all(m[i][j]+m[j][i]==2 for i in I for j in I)
        print("variant",variant,"scaled scores",*h)
        check_products(variant, m)


def check_products(variant, m):
    # R approximates the transport with both marginals S/100.
    a = [F(x,SCALE) for x in A[variant]]
    b = [F(x,SCALE) for x in B[variant]]
    p = [F(x,100) for x in S]
    R = [[p[i]*p[j]*a[i]*b[j]*m[i][j] for j in I] for i in I]
    rows = [sum(r) for r in R]
    cols = [sum(r) for r in zip(*R)]
    err = max(abs(v[i]-p[i]) for v in (rows,cols) for i in I)
    assert err <= EPS
    print("max marginal residual",err)

    def interval(i,j):
        # For every positive entry the cut in the scaling potentials
        # bounds the change by the sum of the 14 marginal errors.
        if m[i][j]:
            k = p[i]*p[j]*m[i][j]
            x,y = (R[i][j]-14*EPS)/k, (R[i][j]+14*EPS)/k
            assert 0 < x <= y
            return x,y
        assert m[j][i]
        u,v = interval(i,i)
        r,s = interval(j,j)
        w,z = interval(j,i)
        return u*r/z,v*s/w

    def bounds(i,j,low,high):
        a,b = interval(i,j)
        c,d = interval(j,i)
        x,y = 2*(c-b),2*(d-a)
        assert F(low,10**5)<x<=y<F(high,10**5)
        print("limiting coefficient for",i,j,"between",F(low,10**5),"and",F(high,10**5))

    bounds(5,2,*[ (145,146), (-37010,-37008) ][variant])
    bounds(3,0,*[ (-162820,-162810), (-145140,-145120) ][variant])


def blocks(r):
    assert r>0
    first = 0
    seq = []
    for size in S:
        n = 62*r*size+3
        seq.append(range(first,first+n))
        first += n
    return seq


def span(group):
    return bit(group.stop)-bit(group.start)


def pair(r):
    groups = blocks(r)
    g = []
    for i,group in enumerate(groups):
        fixed = sum(span(groups[j]) for j in I if arc(i,j))
        n = len(group)
        b = bit(n//2+1)-2
        for _ in group:
            g.append(fixed | b<<group.start)
            b = ((b<<1)&(bit(n)-1)) | (b>>(n-1))
    for i,j in TREE:
        x,y = groups[i][0],groups[j][0]
        assert g[x]&bit(y) and not g[y]&bit(x)
        g[x] ^= bit(y)
        g[y] ^= bit(x)
    f = g.copy()

    def cell(i,k):
        v = groups[i].start+3+k*S[i]*r
        return range(v,v+S[i]*r)

    for (i,j),steps in PATCH.items():
        for a in range(62):
            u = cell(i,a)
            for h in range(steps):
                v = cell(j,(a+h)%62)
                for x in u:
                    f[x] ^= span(v)
                for y in v:
                    f[y] ^= span(u)
    return groups,g,f


def verify_pair(r, output=None):
    groups,g,f = pair(r)
    n = len(g)
    assert n==6200*r+21
    assert [row.bit_count() for row in g]==[row.bit_count() for row in f]
    W = span(groups[2]) | span(groups[5])
    assert all(f[i]==g[i] if W&bit(i) else not ((f[i]^g[i])&W) for i in range(n))
    print("order",n,"incident rows fixed",W.bit_count(),"changed arcs",
          sum((a^b).bit_count() for a,b in zip(f,g))//2)
    assert sum((a^b).bit_count() for a,b in zip(f,g))==6*72*(62*r)**2
    for variant,G in enumerate((g,f)):
        d = [row.bit_count() for row in G]
        assert all(row>=0 and row<bit(n) and not row&bit(i) for i,row in enumerate(G))
        # Reconstruct all arcs using the circle and the independent
        # cell-difference test on every ordered pair of blocks.
        for i,group in enumerate(groups):
            a = span(group)
            for k,x in enumerate(group):
                assert (G[x]&a).bit_count()==len(group)//2
                # A circulant whose intervals cover the next half of the circle.
                t = bit(len(group)//2)-1
                z = t<<(k+1)
                want = ((z & (bit(len(group))-1)) | (z>>len(group))) << group.start
                assert G[x]&a == want
            for j in I:
                if i==j:
                    continue
                step = PATCH.get((i,j),PATCH.get((j,i),0)) if variant else 0
                for u in range(-1,62):
                    src = group[:3] if u<0 else group[3+u*r*S[i]:3+(u+1)*r*S[i]]
                    want = span(groups[j]) if arc(i,j) else 0
                    if step and u>=0:
                        for v in range(62):
                            h = (v-u if arc(i,j) else u-v) % 62
                            if h<step:
                                want ^= span(groups[j][3+v*r*S[j]:3+(v+1)*r*S[j]])
                    for x in src:
                        z = (x==group.start and ((i,j) in TREE or (j,i) in TREE))
                        expected = want ^ (bit(groups[j][0]) if z else 0)
                        assert G[x]&span(groups[j])==expected

        # Find the maximum by scanning target degree classes as bit sets.
        by_score = {}
        for i,t in enumerate(d):
            by_score[t] = by_score.get(t,0) | bit(i)
        peak = 682*r+2
        marked = []
        high = 0
        for i,row in enumerate(G):
            for t,mask in by_score.items():
                hits = row&mask
                if not hits:
                    continue
                assert t-d[i]<=peak
                if t-d[i]==peak:
                    assert hits.bit_count()==1
                    marked.append((i,hits.bit_length()-1))
                if 25*(t-d[i])>=24*peak:
                    assert i in groups[5] and (hits&~span(groups[2]))==0
                    high += hits.bit_count()
        assert marked==[(groups[5][0],groups[2][0])] and high==(62*r+3)**2
        raw = b"".join(row.to_bytes((n+7)//8,"little") for row in G)
        print("variant",variant,"max",peak,"mark",*marked[0],"within four percent",high)
        print("sha256",sha256(raw).hexdigest())
        if output:
            output.mkdir(parents=True,exist_ok=True)
            (output/f"pair-{r}-{variant}.bin").write_bytes(raw)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parameter",default=1,type=int)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    finite_identity()
    verify_pair(args.parameter,args.output)
