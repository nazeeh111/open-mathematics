"""Exact checks of the seekable heights used for rounded price queries."""
from collections import Counter
from itertools import product,permutations
from random import Random

import audit_query_bounds as replay
import price_ideals as source

stats = Counter()


def require(ok,*message):
    if not ok:
        raise ArithmeticError(*message or ('indexed height check failed',))


def check(dims,height,samples=None):
    enc = source.encode(dims,height)
    L = source.layout(dims)
    require(L.bits<=L.X*L.Y*(L.low+8))
    if samples is None:
        samples = product(range(dims[0]),range(dims[1]))
    for i,j in samples:
        require(source.query(dims,enc,i,j)==height(i,j),dims,i,j)
        stats['individual heights']+=1
    stats['packed ideals']+=1
    stats['max coordinate bits']=max(stats['max coordinate bits'],L.Z.bit_length())


def actual():
    # Run the independent reconstruction, comparing its path encoding with
    # our direct-access code on every supplied height, including padding.
    old = replay.ideal

    def inspect(H,depth,order=None):
        expected = old(H,depth,order)
        check((len(H),len(H[0]),depth),lambda i,j:H[i][j])
        return expected

    replay.ideal = inspect
    try:
        replay.main()
    finally:
        replay.ideal = old


def extremes():
    rng = Random(417264)
    for dims in permutations((1,4,8)):
        for level in range(2+sum(dims)):
            check(dims,lambda i,j:min(dims[2],max(0,level-i-j)))
    for dims in permutations((2,33,65)):
        for h in (0,1,dims[2]//2,dims[2]):
            check(dims,lambda i,j:h)
        for _ in range(3):
            A=[]
            for i in range(dims[0]):
                A.append([])
                for j in range(dims[1]):
                    cap=min(A[i][j-1] if j else dims[2],
                            A[i-1][j] if i else dims[2])
                    A[i].append(rng.randint(0,cap))
            check(dims,lambda i,j:A[i][j])
    # A length can be huge without requiring a loop over that length.
    for dims in permutations((2,3,(1<<512)+1)):
        x,y,z = dims

        def value(i,j):
            return max(0,z-i*z//x-j*z//y)

        check(dims,value,product((0,x//2,x-1),(0,y//2,y-1)))
    # Prefix directory indexing on an actual large unary sequence.
    for y in (127,293,1025):
        dims = (1,y,3*y+2)
        check(dims,lambda i,j:3*(y-j)+j%3)


if __name__=='__main__':
    extremes()
    actual()
    for k,v in sorted(stats.items()):
        print(k,v)
