"""Exact spectra on triples of the six-word code's physical sites."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from six_words import REPRESENTATIVES, TERNARY_DIRECTION, digits, graphs, plus


def checks(g, side, p):
    outside = set(range(6)) - set(side)
    return [v for v in product(range(p),repeat=3)
            if all(sum(g[j][i]*x for i,x in zip(side,v))%p==0 for j in outside)]


def syndrome(vectors, label, side, p):
    return tuple(sum(u*label[i] for u,i in zip(v,side))%p for v in vectors)


def triples():
    bg,tg=graphs()
    ws=[(digits(a,2),plus(digits(z,3),digits(TERNARY_DIRECTION,3),3,k))
        for a,z in REPRESENTATIVES for k in range(3)]
    for s in combinations(range(6),3):
        b,t=checks(bg,s,2),checks(tg,s,3)
        counts=Counter((syndrome(b,x,s,2),syndrome(t,y,s,3)) for x,y in ws)
        multiplicity=216//(len(b)*len(t))
        spectrum=Counter()
        for n in counts.values():
            spectrum[Fraction(n,27*multiplicity)] += multiplicity
        if sum(spectrum.values())<216:spectrum[0]=216-sum(spectrum.values())
        assert sum(x*n for x,n in spectrum.items())==1
        purity=sum(x*x*n for x,n in spectrum.items())
        yield s, spectrum,purity




def orbit_data(graph, side, p):
    outside=set(range(6))-set(side)
    reps={}
    for x in product(range(p), repeat=3):
        for z in product(range(p), repeat=3):
            d=tuple(((z[side.index(i)] if i in side else 0)-
                  sum(graph[i][j]*k for j,k in zip(side,x)))%p for i in range(6))
            reps[d]=x
    return reps


def grouped():
    bg,tg=graphs()
    ws=[(digits(a,2),plus(digits(z,3),digits(TERNARY_DIRECTION,3),3,k))
        for a,z in REPRESENTATIVES for k in range(3)]
    for side in combinations(range(6),3):
        b,t=checks(bg,side,2),checks(tg,side,3)
        br,tr=orbit_data(bg,side,2),orbit_data(tg,side,3)
        groups={}
        for i,(x,y) in enumerate(ws):
            syn=(syndrome(b,x,side,2),syndrome(t,y,side,3))
            for j,(z,w) in enumerate(ws):
                db,dt=plus(z,x,2,-1),plus(w,y,3,-1)
                if db not in br or dt not in tr:continue
                # Weyl on A translates i to j, phase depends on its shift
                # and the graph character of i. Its common phase cancels.
                a=3*sum(br[db][k]*x[s] for k,s in enumerate(side))
                a+=2*sum(tr[dt][k]*y[s] for k,s in enumerate(side))
                groups.setdefault((db,dt,syn),[]).append((i,j,-a%6))
        yield side, len(b)*len(t),list(groups.values())

def verify():
    triple_data = list(triples())
    assert Counter(p for _, _, p in triple_data) == {
        Fraction(1,216):12,Fraction(41,8748):7,Fraction(5,972):1}
    for s,spec,pur in triple_data:
        print(s, sorted(spec.items()), 'purity',pur)
    cuts = {s:(n,g) for s,n,g in grouped()}
    for s,spec,pur in triple_data:
        if pur != Fraction(1,216):
            continue
        n, groups = cuts[s]
        if n == 1:
            assert Counter(map(len,groups)) == {3:216,27:3}
            for group in groups:
                if len(group) != 3:continue
                assert len({(i//3,j//3,(j-i)%3) for i,j,_ in group}) == 1
                assert group[0][0]//3 != group[0][1]//3
        else:
            assert n == 3 and Counter(map(len,groups)) == {1:216,9:3}
            other = tuple(i for i in range(6) if i not in s)
            opposite = cuts[other][1]
            fibres = [[i for i,j,_ in g] for g in opposite if all(i==j for i,j,_ in g)]
            expected = {(i,j) for g in fibres for i in g for j in g if i!=j}
            actual = {(i,j) for g in groups if len(g)==1 for i,j,_ in g}
            assert sorted(map(len,fibres)) == [9,9,9] and actual == expected


if __name__ == '__main__':
    verify()
