"""Rank-dependent two-copy constraints for the split-moment relaxation."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from split_purity import N, SWAP, inventories, known, representative, rows_and_target, tensor, transform_row

FULL = (1 << N) - 1


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part-1) & mask


def inventory(left, right):
    return tuple(x.bit_count() for x in (FULL^(left|right), right&~left, left&~right, left&right))


def masks(t):
    word = [j for j,n in enumerate(t) for _ in range(n)]
    return (sum(1<<i for i,w in enumerate(word) if w&2),
            sum(1<<i for i,w in enumerate(word) if w&1))


def haar_rows(rank):
    for t in inventories(N):
        for swap in (False, True):
            B,T = masks(t)
            for joint_b,joint_t in product((False,True),repeat=2):
                coefficients = Counter()
                for I in ((0,B) if B else (0,)) if joint_b else subsets(B):
                    for J in ((0,T) if T else (0,)) if joint_t else subsets(T):
                        E,F = (FULL^B)|I,J
                        C,D = I,J
                        if swap:
                            E,F,C,D = F,E,D,C
                        coefficients[representative(inventory(E,F))] += rank
                        coefficients[representative(inventory(C,D))] -= 1
                yield (('haar', t, swap, joint_b, joint_t), coefficients)


def reduction_rows(rank):
    ppt2 = ((2,-1),(0,3))
    ppt3 = ((3,-1),(0,8))
    for name, bit, trit in [('swap',SWAP,SWAP),('ppt',ppt2,ppt3)]:
        full = tensor(bit,trit)
        marginal_bit = tensor(bit,((1,0),(1,0)))
        marginal_trit = tensor(((1,0),(1,0)),trit)
        for t in inventories(N):
            base = transform_row(t,full)
            a,b,c,d = t
            factors = (8**N,3**N) if name=='ppt' else (2**(N+a+c),3**(a+b))
            for retained, factor, transform in zip(('bit','trit'),factors,(marginal_bit,marginal_trit)):
                additions = transform_row(t,transform)
                coefficients = Counter({k: rank*factor*v for k,v in additions.items()})
                coefficients.subtract(base)
                yield (('reduction',name,t,retained),coefficients)


def rows(rank):
    base,target=rows_and_target()
    free=sorted({representative(t) for t in inventories(N) if known(t) is None})
    for label,coefficients in (*haar_rows(rank),*reduction_rows(rank)):
        constant=sum((known(rep)*coef for rep,coef in coefficients.items() if known(rep) is not None),Q(0))
        vector=[coefficients[rep] for rep in free]
        base.append((label,constant,vector))
    return base,target


# Ordered by the 50 unknown joint support inventories of split_purity.py.
WITNESS = (
    (1, 162), (1, 54), (1, 18), (1, 6), (1, 162),
    (1, 324), (1, 108), (1, 36), (1, 108), (1, 324),
    (1, 648), (1, 216), (1, 72), (1, 216), (1, 648),
    (7, 5184), (1, 48), (1, 144), (1, 432), (109, 90720),
    (7, 192), (7, 576), (7, 1728), (1, 24), (1, 72),
    (1, 12), (1, 324), (1, 108), (1, 36), (1, 324),
    (1, 648), (1, 216), (1, 216), (157, 90720), (7, 5184),
    (1, 144), (1, 432), (613, 483840), (7, 576), (7, 1728),
    (1, 72), (1, 648), (1, 216), (1693, 1088640), (7, 5184),
    (1, 432), (4037, 3265920), (7, 1728), (7, 5184), (73, 69120),
)


def verify():
    values = [Q(*pair) for pair in WITNESS]
    for rank in (6,7,8):
        forms,target = rows(rank)
        assert len(values) == len(target) == 50
        for label, constant, row in forms:
            assert constant + sum(a*b for a,b in zip(row,values)) >= 0, (rank,label)
        purity = sum(x*z for x,z in zip(values,target))
        assert purity == Q(1,6) and purity >= Q(1,rank)
        print(f"rank bound {rank}: exact feasible assignment for {len(forms)} inequalities")


if __name__=='__main__':
    verify()
