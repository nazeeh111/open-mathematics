"""Check the outside switches and the isotopy count at order 82."""
from math import gcd
from attainment import before_after, table
from orders import as_square, latin, distances


def switches(base, low, high):
    A=[row.copy() for row in base]
    for r,row in enumerate(A):
        if low >> (r%2) & 1:
            row[0],row[1]=row[1],row[0]
        if high >> (r%41) & 1:
            row[80],row[81]=row[81],row[80]
    latin(A)
    return A


def profile(P):
    return [[sum(abs(a-b) for a,b in zip(x,y)) for y in P[:i]]
            for i,x in enumerate(P)]


def affine_stabilizers():
    low,high={45,37},{36,77}
    all_maps,both=set(),set()
    for a in range(82):
        if gcd(a,82)>1:
            continue
        for t in range(82):
            def image(s):
                return {(a*x+t)%82 for x in s}
            if image(low)==low:
                assert (a,t) in ((1,0),(81,0))
            if image(high)==high:
                all_maps.add(a%41)
                if image(low)==low:
                    both.add((a,t))
    assert all_maps==set(range(1,41)) and both=={(1,0)}


def orbit_count(p,affine):
    # Count cycles directly instead of using the orders of the units.
    total=size=0
    for a in (range(1,p) if affine else [1]):
        for b in range(p):
            unseen=set(range(p))
            cycles=0
            while unseen:
                x=next(iter(unseen))
                while x in unseen:
                    unseen.remove(x)
                    x=(a*x+b)%p
                cycles+=1
            total+=2**cycles
            size+=2  # No permutation followed by complement fixes a binary word of odd length.
    assert total%size==0
    return total//size


def brute(p,affine):
    seen=set()
    count=0
    for word in range(1<<p):
        if word in seen:
            continue
        count+=1
        for a in (range(1,p) if affine else [1]):
            for b in range(p):
                x=sum(((word>>i)&1)<<((a*i+b)%p) for i in range(p))
                seen.update([x,((1<<p)-1)^x])
    return count


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    P=table(before_after())
    A=as_square(P)
    assert A[0][:2]==[45,37] and A[0][-2:]==[36,77]
    assert all(A[r][j]==(A[0][j]-r)%82 for r in range(82) for j in range(82))
    D=profile(P)
    for low,high in [(1,0),(0,1),(3,2**41-1),(2,0x1296aca1),(1,91)]:
        L=switches(A,low,high)
        Q=as_square(L)
        assert profile(Q)==D
        assert distances(Q)==2952
        assert all(min(80,max(y,1))==min(80,max(z,1))
                   for row,col in zip(P,Q) for y,z in zip(row,col))
    affine_stabilizers()
    for p in [3,5,7]:
        for aff in (False,True):
            assert orbit_count(p,aff)==brute(p,aff)
    F,T=orbit_count(41,True),orbit_count(41,False)
    assert (F,T)==(670460217,26817356776)
    assert (F-1)+(T-1)+1==27487816992
    print("All tested switches preserve the complete distance matrix.")
    print("Distinct non-group isotopy classes from the switches", F+T-1)
