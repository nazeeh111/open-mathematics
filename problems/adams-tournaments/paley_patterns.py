"""Length-specific simple path differences in doubly regular tournaments."""
from collections import Counter
from math import factorial


def transpose(k):
    return k[0], k[2], k[1]


def matrix_product(x, y, t):
    # Convert diagonal, arc, reverse-arc entries to coefficients of I,A,J.
    a, b, c = x[0]-x[2], x[1]-x[2], x[2]
    d, e, f = y[0]-y[2], y[1]-y[2], y[2]
    i = a*d-(t+1)*b*e
    arc = a*e+b*d-b*e
    j = a*f+c*d+(t+1)*b*e+(2*t+1)*(b*f+c*e)+(4*t+3)*c*f
    return i+j, arc+j, j


def identifications(length):
    def grow(word, largest):
        if len(word) == length+1:
            if word[0] != word[-1]:
                yield word
            return
        for x in range(largest+2):
            if x not in word[-2:]:
                yield from grow(word+(x,), max(x, largest))
    yield from grow((0,), 0)


def signed_count(word, t):
    terminal = word[-1]
    weights = {}
    ones = (1, 1, 1)

    def put(x, y, kernel):
        if x > y:
            x, y, kernel = y, x, transpose(kernel)
        weights[x, y] = tuple(a*b for a, b in zip(weights.get((x,y), ones), kernel))

    def get(x, y):
        if x < y:
            return weights.get((x,y), ones)
        return transpose(weights.get((y,x), ones))

    vertices = set(word)
    scalar = 1
    for x, y in zip(word, word[1:]):
        put(x, y, (0, 1, 0))
    if (0, 0, 0) in weights.values():
        return 0
    while len(vertices) > 2:
        for v in sorted(vertices-{0,terminal}):
            neighbors = [w for w in sorted(vertices-{v}) if (min(w,v),max(w,v)) in weights]
            if len(neighbors) <= 2:
                break
        else:
            raise ValueError('unreduced quotient', word)
        if len(neighbors) == 2:
            x, y = neighbors
            put(x, y, matrix_product(get(x,v),get(v,y),t))
        elif neighbors:
            diag, forward, reverse = get(v, neighbors[0])
            scalar *= diag+(2*t+1)*(forward+reverse)
        else:
            scalar *= 4*t+3
        for w in neighbors:
            del weights[min(v,w),max(v,w)]
        vertices.remove(v)
    _, forward, reverse = get(0, terminal)
    return scalar*(forward-reverse)


def differences(length):
    values = [0]*length
    for word in identifications(length):
        weight = 1
        for size in Counter(word).values():
            weight *= (-1)**(size-1)*factorial(size-1)
        for i in range(length):
            values[i] += weight*signed_count(word, i+1)
    newton = []
    while values:
        newton.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return newton


if __name__ == '__main__':
    for length in range(2,10):
        try:
            print(length+1, differences(length), flush=True)
        except ValueError as err:
            print(length+1, err, flush=True)
            break
