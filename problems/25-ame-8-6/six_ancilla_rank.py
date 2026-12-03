"""Additional necessary inequalities at six-trit Schmidt rank thirteen."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
from six_ancilla_moments import key, polynomial, witness
from split_purity import inventories, tensor

RANK = 13


def test_rank_marginal(p):
    a = [p[key((6-k,k,0,0),0)] for k in range(7)]
    assert a[6] >= F(1,RANK)
    for j in range(7):
        assert RANK*a[j] >= a[6-j]
        coefficients = [(-1)**(j-l)*comb(j,l)*3**l for l in range(j+1)]
        direct = sum(c*a[l] for l,c in enumerate(coefficients))
        reflected = sum(c*a[6-l] for l,c in enumerate(coefficients))
        assert 0 <= direct <= RANK*reflected


def test_reduction(p):
    for kind in ('swap','ppt'):
        def tr(d):
            return ((1,1),(1,-1)) if kind=='swap' else ((d,-1),(0,d*d-1))
        identity = ((1,0),(1,0))
        for inv,k in product(inventories(6),range(3)):
            two = [sum(tr(6)[int(k>0)][i]*tr(6)[int(k>1)][j]
                       for i,j in product(range(2),repeat=2) if i+j==l)
                   for l in range(3)]
            def moment(six, whole):
                return sum(c*m*p[key(u,l)] for u,c in six.items() for l,m in enumerate(whole))
            tot = moment(polynomial(inv,tensor(tr(2),tr(3))),two)
            for keep_trits in (True,False):
                left = identity if keep_trits else tr(2)
                right = tr(3) if keep_trits else identity
                factor = 1
                for j,n in enumerate(inv):
                    dim,h = (2,j//2) if keep_trits else (3,j%2)
                    a,b = tr(dim)[h]
                    factor *= (dim*a+b)**n
                if keep_trits:
                    for n,(a,b) in zip((2-k,k),tr(6)):
                        factor *= (6*a+b)**n
                reduced = moment(polynomial(inv,tensor(left,right)),(1,) if keep_trits else two)
                assert RANK*factor*reduced >= tot


def test_filters(p):
    @lru_cache(maxsize=None)
    def moment(t,b):
        bits = b & 63
        both = t & bits
        inventory = (6-(t|bits).bit_count(),(t^both).bit_count(),
                     (bits^both).bit_count(),both.bit_count())
        return p[key(inventory,(b>>6).bit_count())]
    def submasks(m,joint):
        if joint:
            return sorted({0,m})
        values=[m]
        while m:
            m=(m-1)&m
            values.append(m)
        return values
    for (a,b,c,d),k in product(inventories(6),range(3)):
        tmask = ((1<<(a+b))-(1<<a)) | ((1<<6)-(1<<(6-d)))
        bmask = ((1<<6)-(1<<(a+b))) | (((1<<k)-1)<<6)
        for jt,jb in product((False,True),repeat=2):
            mass=0
            trits=0
            other=0
            for t,w in product(submasks(tmask,jt),submasks(bmask,jb)):
                mass += moment(t,w)
                trits += moment(t|(63^tmask),w)
                other += moment(t,w|(255^bmask))
            assert RANK*min(trits,other) >= mass


if __name__=='__main__':
    p=witness()
    test_rank_marginal(p)
    test_reduction(p)
    test_filters(p)
    print("Rank-13 MacWilliams, complementary, reduction and postselection inequalities pass")
