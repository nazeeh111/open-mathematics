"""Replay an exact two-basis test at the first uncovered dimension."""
from itertools import product
from random import Random
from check import P, inverse, signed_pairs


def multiply(a, b):
    return [[sum(x*y for x,y in zip(row,col)) % P for col in zip(*b)] for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def switch(a, i, j):
    # Replace input form j by output form i, exchanging the two labels.
    n = len(a)
    inputs, outputs = identity(n), [row[:] for row in a]
    inputs[j], outputs[i] = outputs[i], inputs[j]
    u_inv = inverse(inputs)
    if u_inv is None or inverse(outputs) is None:
        return None
    return multiply(outputs, u_inv)


def survives(a):
    pairs = list(signed_pairs(a))
    return bool(pairs) and all(min(sizes) >= 3 for _, sizes in pairs)


def run():
    rng = Random(27)
    # The top two input and output rows of the Walsh block supply initial sign pairs.
    base = [[(-1)**(bin(i & j).count('1')) % P for j in range(8)] + [0]
            for i in range(8)] + [[0]*8+[1]]
    for trial in range(1,201):
        # Mix the seven other rows and columns independently.
        a = [row[:] for row in base]
        for _ in range(32):
            group = rng.choice(((2,4,6,8), (3,5,7)))
            i,j = rng.sample(group,2)
            u = rng.randrange(1,P)
            a[i] = [(x+u*y) % P for x,y in zip(a[i],a[j])]
            for row in a:
                row[j] = (row[j]+u*row[i]) % P
        b = inverse(a)
        if not survives(a) or not survives(b):
            continue
        for i,j in product(range(9),repeat=2):
            c = switch(a,i,j)
            if c is None or (survives(c) and survives(inverse(c))):
                continue
            # Cross-check by direct evaluation in the original presentation.
            x = next((1,)+xs for xs in product(range(1,P),repeat=8)
                     if all(sum(v*w for v,w in zip(row,(1,)+xs)) % P for row in a))
            print('trial, exchanged output/input (zero based):',trial,i,j)
            print('matrix:',a)
            print('signed pairs before:',list(signed_pairs(a)),list(signed_pairs(b)))
            print('signed pairs after:',list(signed_pairs(c)),list(signed_pairs(inverse(c))))
            print('input:', x, 'output:', [sum(v*w for v,w in zip(row,x)) % P for row in a])
            return
    raise AssertionError('fixture search exhausted')


if __name__ == '__main__':
    run()
