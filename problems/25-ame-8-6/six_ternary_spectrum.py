"""Four-site-invisible logical ternary Weyls of the fixed six-site code space."""
from itertools import product

points = tuple(product(range(2), range(3)))
digits = tuple(product(range(3), repeat=2))


def representatives():
    words = set()
    def visit(row):
        if len(row) == 6:
            if any(sum(v[i] for v in row)%3 for i in (0,1)):
                return
            if sum(x*q-y*p for (x,y),(p,q) in zip(points,row))%3:
                return
            words.add(min(tuple(((p+k*x)%3,(q+k*y)%3) for (p,q),(x,y) in zip(row,points))
                          for k in range(3)))
            return
        x,y = points[len(row)]
        for p,q in digits:
            if all(((x-X)*(q-Q)-(y-Y)*(p-P))%3
                   for (X,Y),(P,Q) in zip(points,row)):
                visit((*row,(p,q)))
    visit(((0,0),))
    return sorted(words)


def main():
    words = representatives()
    assert len(words)==6
    assert all(sum(p*v-q*u for (p,q),(u,v) in zip(a,b))%3==0 for a in words for b in words)
    # Quotient by constant shifts and by the sites' coordinate vector.
    def total(coeff):
        row = [(sum(k*w[i][0] for k,w in zip(coeff,words))%3,
                sum(k*w[i][1] for k,w in zip(coeff,words))%3) for i in range(6)]
        return min(tuple(((p+k*x)%3,(q+k*y)%3) for (p,q),(x,y) in zip(row,points))
                   for k in range(3))
    span = {total(coeff) for coeff in product(range(3),repeat=6)}
    assert len(span)==27
    print('Nonzero invisible labels:',len(words),'commuting span:',len(span))
    for w in words: print(w)

if __name__=='__main__':
    main()
