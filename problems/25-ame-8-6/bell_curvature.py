"""Exact Fourier-mode Hessian of total normalized balanced-cut purity."""
from collections import Counter, defaultdict
from itertools import product
from bell_search import BINARY_PHASE, TERNARY_PHASE, cut_data, quadratic_character


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def modes(p, weights, matrix):
    fibre = [row[0][0] for row in matrix]
    directions = [d for _,d,_ in matrix[0]]
    group = defaultdict(list)
    for scalars in product(range(p),repeat=len(directions)):
        displacement = tuple(dot(scalars,coords)%p for coords in zip(*directions))
        frequency = tuple(sum(a*(quadratic_character(weights,c,d)+s)
                              for a,(c,d,s) in zip(scalars,row))%p for row in matrix)
        group[frequency].append(displacement)
    zero = (0,)*len(directions)
    out = {}
    for k in product(range(p),repeat=4):
        target = tuple(-dot(k,c)%p for c in fibre)
        def phases(key):
            return Counter(dot(k,d)%p for d in group[key])
        out[k] = phases(zero), phases(target)
    return out


def cost(x,y):
    # |exp(2πi(a/2+b/3)) - 1|² indexed by its exponent modulo 6.
    norms = (0,1,3,4,3,1)
    return sum(n*m*norms[(3*a+2*b)%6] for a,n in x.items() for b,m in y.items())


def spectrum():
    curvature = Counter()
    for b,t in zip(cut_data(2),cut_data(3)):
        if not b: continue
        v = modes(2,BINARY_PHASE,b)
        w = modes(3,TERNARY_PHASE,t)
        for i,(z_i,t_i) in v.items():
            for j,(z_j,t_j) in w.items():
                curvature[i,j] += cost(t_i,t_j)-cost(z_i,z_j)
    return curvature


if __name__=='__main__':
    vals=spectrum()
    signs = tuple(sum((v>0)-(v<0)==sgn for v in vals.values()) for sgn in (-1,0,1))
    assert signs == (1292, 1, 3) and min(vals.values()) == -202
    print('negative, zero, positive', *signs)
    print('lowest',min((v,k) for k,v in vals.items()))
