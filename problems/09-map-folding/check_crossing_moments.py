from collections import Counter
from itertools import combinations, permutations, product

from crossing_moments import histogram, model, witness
from short_seam_runs import labels_of


def direct(n,w):
    _,pages = model(n,w)
    edges = sum(pages,[])
    result = Counter()
    def visit(order,left):
        if not left:
            pos = order.index
            score = sum(pos(a)<pos(c)<pos(b)<pos(d) or pos(c)<pos(a)<pos(d)<pos(b)
                        for page in pages for (a,b),(c,d) in combinations(page,2))
            result[score] += 1
        for v in left:
            if all(b!=v or a not in left for a,b in edges):
                visit(order+[v],left-{v})
    visit([],set(range(3*n)))
    return result


if __name__=='__main__':
    for bits in product('01',repeat=7):
        w = ''.join(bits)
        assert histogram(2,w)==direct(2,w)
    for w,h in [('0111110011001110111101',{1:2,2:2}),('1110101101001101111010',{0:1,2:3})]:
        assert direct(5,w)==histogram(5,w)==h
        order = witness(5,w)
        assert (order is not None)==(0 in h)
        if order is not None:
            assert labels_of(5,order)==w
        print(w,h)

    # Uniform distributions on actual extensions, allowing their totals to differ.
    from fractions import Fraction
    for word,expected in [('011101111101001110111111010',{1:4,3:2}),
                          ('111001100001111000111101010',{0:2,2:6,3:1})]:
        h = direct(6,word)
        assert h==expected
        assert [Fraction(sum(w*x**i for x,w in h.items()),sum(h.values())) for i in (1,2)] == [
            Fraction(5,3),Fraction(11,3)]
    for word,expected in [('11001101111101001001001111101110',{1:1,2:3,4:1,5:2,6:3}),
                          ('11100110010001011011100111101100',{0:3,1:1,2:10,3:4,4:14,5:6,6:8,7:4})]:
        h = direct(7,word)
        assert h==expected
        assert [Fraction(sum(w*x**i for x,w in h.items()),sum(h.values())) for i in (1,2,3)] == [
            Fraction(39,10),Fraction(187,10),Fraction(987,10)]

    from moment_bounds import decide,decide_from_sums,psd
    assert not psd([[0,1],[1,1]]) and psd([[0,0],[0,1]])
    for raw in product('01',repeat=7):
        word = ''.join(raw)
        assert decide(2,word)==bool(direct(2,word).get(0))
    assert decide_from_sums([4,6],0) is None

    from moment_bounds import count_folds, count_interval
    for raw in product('01', repeat=7):
        word = ''.join(raw)
        assert count_folds(2, word) == direct(2, word)[0]
    for weights in product(range(3), repeat=5):
        moments = [sum(w*x**j for x,w in enumerate(weights)) for j in range(10)]
        previous = (0,sum(weights))
        for d in range(5):
            lower, upper = count_interval(moments, d)
            assert previous[0] <= lower <= weights[0] <= upper <= previous[1]
            previous = lower, upper
        assert previous == (weights[0],weights[0])

    # Same raw moments, including the number of extensions. Both inputs
    # have exactly one 1-label incident at every interior grid vertex.
    from strip_join import hinges
    for word, expected in [('0100100010001000010001000100011010100', {1:7,3:25,5:4}),
                           ('0100100010000010010001000100001010101', {0:1,2:19,4:16})]:
        n = 8
        edge = {(a,b):int(bit) for (a,b,_),bit in zip(hinges(3,n),word,strict=True)}
        for r in range(2):
            for c in range(n-1):
                a = r*n+c
                assert edge[a,a+1]+edge[a+n,a+n+1]+edge[a,a+n]+edge[a+1,a+n+1] == 1
        h = direct(n,word)
        assert h == expected
        assert [sum(v*x**j for x,v in h.items()) for j in range(3)] == [36,102,332]
