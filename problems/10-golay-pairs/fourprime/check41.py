"""Locate the p=41 comparison within the full archive at length 164.

The one-factor traversal imposes both the first-mask form and Q | T.
At 41 there are extra first masks of the same form whose partners omit
one irreducible factor of Q. No theorem using primitivity is used here.
"""
from collections import Counter
from modular import C, D, from_file, ones, parity, star
from replay import main_mask, direct
from golay_support import remainder

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def main():
    p=41
    n=4*p
    Q=3^(3<<p)
    H=ones(n)
    J=ones(p)
    R=H//5
    records=set(from_file(D/'signs.tsv'))
    full=records|{(t,s) for s,t in records}
    assert (len(records),len(full))==(2635,5258)
    restricted=set(from_file(C/'signs-164.tsv'))
    assert len(restricted)==631
    family=set()
    for s,t in full:
        w=(s^R)&J
        if s^R!=w*(H//J):
            continue
        assert w and star(w,p)==w and not w&1
        v=(w>>1)&ones(p//2)
        assert main_mask(p,v)==s
        family.add((s,t))
    assert {e for e in family if not remainder(e[1],Q)}==restricted
    difference=family-restricted
    assert (len(family),len(difference))==(694,63)
    assert not ({s for s,t in restricted}&{s for s,t in difference})
    assert len({s for s,t in family})==140
    for s in {s for s,t in family}:
        assert direct(n,s)=={t for x,t in family if x==s}
    def valuation(s,f):
        from even_factors import quotient
        v=0
        while not remainder(s,f):
            v+=1
            s=quotient(s,f)
        return v
    polys=[3,0x17ce7d,0x1b4e5b]
    orders=Counter(tuple(valuation(s,f) for f in polys) for s,t in difference)
    assert all(u==1 and (a==3 and b>=4 or a>=4 and b==3) for u,a,b in orders)
    assert sum(parity(n,s,t) is not None for s,t in difference)==2
    print("164 comparison",len(restricted),"extra",len(difference),"orders",dict(orders))


if __name__=='__main__':
    main()
