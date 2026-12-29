"""Check the second values in both settings by counting on actual affine grids.

The proof of the gaps in Appendices E through G is mathematical. This file
tests the numerical inputs, the strict restriction branches and the examples.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb

F = range(5)
G = range(1, 5)
N = [1, 3, 8, 24, 64, 192, 512, 1536, 4096]
R = [0, 2, 4, 12, 32, 96, 256, 768, 2048]
N2 = [0, 4, 9, 25, 72, 200, 576, 1600, 4608]
R2 = [0, 3, 6, 13, 36, 100, 288, 800, 2304]


def line_profiles():
    # There are six points on a projective line over the five-element
    # field. The number of zeros in the union sums to the union size.
    for m in (6, 7, 8):
        cases = 0
        for zeros in combinations_with_replacement(range(m-3), 6):
            if sum(zeros) != m:
                continue
            f, g, h = zeros.count(m-4), zeros.count(m-5), zeros.count(0)
            if m == 6:
                assert h == f and 4*comb(f, 2) + 6*f*g <= 24*h
            elif m == 7:
                assert 2*f*g + 3*comb(g, 2) <= 9*h
            else:
                assert 2*comb(g, 2) <= h
            cases += 1
        assert cases > 0
        print("Projective line, union size", m, "zero profiles", cases)
    # r and s count supports through a given coordinate pair. Bound
    # them by the numbers of candidate four- and five-element subsets.
    for r in range(comb(15, 2)+1):
        for s in range(comb(15, 3)+1):
            rhs = 4*comb(r, 2) + 2*r*s + comb(s, 2)
            assert rhs == comb(2*r+s, 2)-r >= 9*r + 5*s - 15
    # The signed correction is for three times the count.
    assert 10190 - 136*15 == 8150 > 3*2716
    print("Weighted support incidence and final bound", 2717)


def inequalities():
    # The strengthened rank-five row, independently of the earlier
    # certificate giving 196 for a smaller minimum hyperplane deficit.
    a = (1, 123, -231, 579)
    gaps = [sum(v*comb(z,j) for j,v in enumerate(a)) - 4**(z+(10-z)%2)
            for z in range(7)]
    assert gaps == [0, 108, 0, 0, 1167, 0, 4758]
    q = Q(4**10-sum(v*comb(10,j)*(5**(5-j)-1)//4
                   for j,v in enumerate(a)), 5**5)
    assert q == Q(152256,625) > 243
    print("Rank five, ten labels, slacks", gaps, "bound", q)
    for n in (5,7):
        strict = ([12*16+8, 120*2, int(q)] if n==5 else
                  [104*16, 832*2, 11*144+96, 24*48+16*32, 224*6+64*4,
                   1024+6*192//2, 1647])
        assert min(strict) >= N2[n]
        for s in range(1,n):
            assert N[s]*N[n-s] == N[n]
            assert min(N2[s]*N[n-s], N[s]*N2[n-s]) >= N2[n]
        print("Ordinary strict branches", n, strict)
    # Distribution of a linear form on a product of up to three pairs.
    for k in range(1,4):
        for hist in product(((8,0,0,0,0), (4,1,1,1,1), (0,2,2,2,2)), repeat=k):
            counts = (1,0,0,0,0)
            for h in hist:
                counts = tuple(sum(counts[i]*h[(j-i)%5] for i in F) for j in F)
            assert sum(counts) == 8**k
            assert min(t for t in counts if t) >= 8**(k-1)
    strict_other = {
        4: [36, 39],
        5: [108, 120, 103],
        6: [288, (96-16)*4, 36*8, 304, 425],
        7: [832, (288-64)*4, 104*8, (36-4)*25, 896, 933],
        8: [36*256//4, 104*96//4, 300*32//4, 1728+3*256, (925-256)*4,
            2304, 2717],
    }
    for n in range(4,9):
        assert N2[n] == 8*N2[n-2] and R2[n] == 4*N2[n-2]
        assert R2[n] <= min(6*N[n-2], 5*R[n]//4)
        if n%2:
            assert Q(R2[n],R[n]) == Q(25,24) <= 1 + Q(2,24)*Q(3,4)
        else:
            assert Q(R2[n],R[n]) == Q(9,8) <= 1 + Q(2,8)*Q(3,4)
        for s in range(1,n):
            j = n-s
            if R[s]*N[j] < R2[n]:
                assert s > 1 and R2[s]*N[j] >= R2[n]
            if N[s]*R[j] < R2[n]:
                assert j >= 2 and N[s]*R[j] == R[n]
                assert min(N2[s]*R[j],N[s]*R2[j]) >= R2[n]
                assert 4*N[j-2] == R[j]
        if n != 5:
            assert 5*N[n-2]-4**(n-4) >= R2[n]
        q0 = (3, 9, 24, 72, 192)[n-4]
        bounds = [12*q0, N[n-1]//2 + 9*q0] + strict_other[n]
        assert min(bounds) >= R2[n]
        print("Deletion strict branches", n, bounds)


def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))%5


def examples():
    # In each dimension use one invertible matrix and one pair of
    # translated targets for both second counts. For n>=4 prepend
    # minimizing pairs, cutting the first of these pairs.
    pair = ((1,1), (1,4))
    scalar = ((1,),)
    unit = ((1,0),(0,1))
    three = ((1,1,0),(1,4,0),(2,1,1))
    for n in range(1,9):
        end = scalar if n==1 else unit if n%2==0 else three
        blocks = [pair]*((n-len(end))//2)+[end]
        A = []
        pos = 0
        for block in blocks:
            A.extend((0,)*pos+row+(0,)*(n-pos-len(row)) for row in block)
            pos += len(block)
        assert len(A) == n and all(len(row)==n for row in A)
        # Each block maps its entire field bijectively.
        for block in blocks:
            assert len({tuple(dot(row,x) for row in block)
                        for x in product(F,repeat=len(block))}) == 5**len(block)
        if n==1:
            adj = (0,)
            v,k = (1,),1
        elif n==2:
            adj = (1,1)
            v,k = (0,1),2
        else:
            adj = (0,)*(n-1)+(1,) if n%2 else (0,)*(n-2)+(1,1)
            v,k = ((2,1,0) if n==3 else (3,1)+(0,)*(n-2)),0
        a = tuple((3*i+1)%5 for i in range(n))
        b = tuple((dot(row,a)+t)%5 for row,t in zip(A,adj,strict=True))
        c = (dot(v,a)+k)%5
        before = after = 0
        for x in product(*(tuple(t for t in F if t!=a0) for a0 in a)):
            if all(dot(row,x)!=t for row,t in zip(A,b,strict=True)):
                before += 1
                after += dot(v,x)!=c
        assert (before,after) == (N2[n],R2[n])
        print("Second counts, translated example",n,before,after)


if __name__ == "__main__":
    line_profiles()
    inequalities()
    examples()
