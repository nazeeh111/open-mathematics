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
