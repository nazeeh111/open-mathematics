from math import comb
from itertools import permutations
from check_crossing_moments import direct
from page_shell import model


def coefficients(start, degree):
    return [(-1)**i*comb(start+i-1,i)*comb(start+degree,degree-i) for i in range(degree+1)]


def check():
    for start in (1,2,8,51):
        for degree in range(12):
            weights = coefficients(start,degree)
            for power in range(degree+1):
                assert sum(w*(18*(start+i))**power for i,w in enumerate(weights))==int(power==0)
    counts = direct(4,'00000001111111000')
    assert [counts[i] for i in range(4)]==[19,6,96,112]
    other = counts.copy()
    other[0] = 0
    for i,w in enumerate(coefficients(1,2),1):
        other[i] += counts[0]*w
    assert min(other.values())>=0
    for power in range(3):
        assert sum(w*i**power for i,w in other.items())==sum(w*i**power for i,w in counts.items())
    for k in range(2,7):
        n = 2*k
        _,pages = model(n,'0'*(2*n-1)+'1'*(2*n-1)+'0'*(n-1))
        for perm in permutations(range(k-1)):
            cols = list(range(0,n,2))+[n-1]+[2*i+1 for i in perm]
            stack = [r*n+c for c in cols for r in (range(3) if c%2==0 else (2,1,0))]
            pos = {v:i for i,v in enumerate(stack)}
            assert all(pos[a]<pos[b] for page in pages for a,b in page)
            score = sum(pos[a]<pos[c]<pos[b]<pos[d] for page in pages for a,b in page for c,d in page)
            assert score==18*sum(x<y for i,x in enumerate(perm) for y in perm[i+1:])
    print("Verified integer redistribution, the width-four histogram, and packet scores through width twelve.")


if __name__=='__main__':
    check()
