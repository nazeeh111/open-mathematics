"""Independent counts and rank checks for the changing-page recognizer."""
from collections import Counter
from itertools import combinations, product
from math import comb

from closure import maekawa

from changing_page import count
from strip_join import hinges, orders


def labels(n, order):
    pos = {v:i for i,v in enumerate(order)}
    assert sorted(pos) == list(range(3*n)) and len(order)==3*n
    sides = [[] for _ in range(4)]
    bits = []
    for a,b,p in hinges(3,n):
        bits.append(str(int(pos[a]>pos[b]) ^ (sum(divmod(a,n))%2)))
        i,j = sorted((pos[a],pos[b]))
        for k,l in sides[p]:
            assert (i<k<j)==(i<l<j)
        sides[p].append((i,j))
    return ''.join(bits)


def module(m, selection):
    # R, a permutation of paired steps LL and RR, R
    assert m%2==0 and len(selection)==m//2
    left,right = 0,2*m-1
    cols = [right]
    right -= 1
    for j in range(m-1):
        if j in selection:
            cols.extend((left,left+1))
            left += 2
        else:
            cols.extend((right,right-1))
            right -= 2
    assert left==right==m
    cols.append(right)
    result = [(0,c) for c in cols]
    for c in reversed(cols):
        result.extend((r,c) for r in ((1,2) if c%2 else (2,1)))
    return result


def family(m, x, y):
    n = 4*m
    return tuple([r*n+c for r,c in module(m,x)] +
                 [(2-r)*n+n-1-c for r,c in module(m,y)])


def crossed(m, x, y):
    n = 4*m
    # Exchange B,C in the first module. The second is unchanged.
    a = [(3-r if r else 0)*n+c for r,c in module(m,x)]
    b = [(2-r)*n+n-1-c for r,c in module(m,y)]
    return tuple(a[:2*m]+b[:2*m]+a[2*m:]+b[2*m:])


def exercise():
    for m in range(2,12,2):
        choices = list(combinations(range(m-1),m//2))
        zero = choices[0]
        word = labels(4*m, family(m,zero,zero))
        other = labels(4*m, crossed(m,zero,zero))
        assert len(choices)==comb(m-1,m//2)
        for x in choices:
            assert labels(4*m, crossed(m,x,zero)) == other
            assert labels(4*m, crossed(m,zero,x)) == other
            assert labels(4*m, family(m,x,zero)) == word
            assert labels(4*m, family(m,zero,x)) == word
        print('arm',m,'orders per seam at least',len(choices),flush=True)
        if m<=4:
            stats = Counter()
            k,o = count(4*m,word,stats)
            assert k>=len(choices)**2 and labels(4*m,o)==word
            t,w = count(4*m,other)
            assert t>=len(choices)**2 and labels(4*m,w)==other
            assert stats
            print('sequential and overlapping counts', k,t,flush=True)


def splices():
    for m in (2,4,6):
        choices = list(combinations(range(m-1),m//2))
        folds = [crossed(m,x,y) for x in choices for y in choices]
        n = 4*m
        word = labels(n,folds[0])
        for i,prefix in enumerate(folds):
            for j,suffix in enumerate(folds):
                candidate = prefix[:n]+suffix[n:]
                try:
                    accepted = labels(n,candidate)==word
                except AssertionError:
                    accepted = False
                assert accepted==(i==j)
        print('Verified identity matrix of order',len(folds),flush=True)


def census():
    for n in range(1,5):
        truth = Counter(labels(n,o) for o in orders(3,n))
        tests = 0
        for raw in product('01',repeat=5*n-3):
            w = ''.join(raw)
            if n==4 and not maekawa(n,w):
                continue
            tests += 1
            k,o = count(n,w)
            assert k==truth[w] and ((o is None)==(k==0)), (n,w,k)
            if k:
                assert labels(n,o)==w
        print(n, tests, 'words,',len(truth),'positive,',sum(truth.values()),'orders',flush=True)


def certificates():
    # README, whole-page support, split closure and PR 11's equal-moment pairs.
    for word, expected in [
        ('001010000111101000010000110',0),
        ('101110110001010111010001100',0),
        ('0000011011100011001000',0),
        ('0111110011001110111101',0),('1110101101001101111010',1),
        ('011101111101001110111111010',0),('111001100001111000111101010',2),
        ('11001101111101001001001111101110',0),('11100110010001011011100111101100',3),
        ('0100100010001000010001000100011010100',0),
        ('0100100010000010010001000100001010101',1),
        ('10001001011010011000010110110101001001001000010101000101101101',0),
        ('101111101000',3),
    ]:
        n = (len(word)+3)//5
        k,o = count(n,word)
        assert k==expected and ((o is None)==(k==0))
        if k:
            assert labels(n,o)==word
        print(n,word,k,flush=True)


def restricted_obstruction():
    # The cancellation example already fails on its upper two rows.
    # Use the older, independent exact brancher on that restriction.
    from closure import problem, close, witness
    word = '11111111000010101001010110000001010100000101010100111000110000'
    edges, pairs = problem(13,word)
    upper = [e for e in edges if max(e[:2])<26]
    tests = [pair for pair in pairs if max(pair)<26]
    assert witness(13,upper,tests,close(13,upper,tests)) is None
    print('Verified the upper-strip rejection of the cancellation fixture.')


if __name__=='__main__':
    census()
    exercise()
    splices()
    certificates()
    restricted_obstruction()
