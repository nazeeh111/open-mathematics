"""Test global crossing-parity equations and transitivity on three-row grids."""
from itertools import combinations
from closure import close, maekawa, problem
from obstruction import LABELS, valid_orders


def reduce_basis(equations):
    """Constant bit is bit 0. Return reduced rows with leftmost (highest) pivots."""
    basis = {}
    for row in equations:
        while row > 1:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
        if row == 1:
            return None
    for p in sorted(basis):
        for q in basis:
            if q > p and basis[q] >> p & 1:
                basis[q] ^= basis[p]
    return basis


def affine_test(n, bits, extra=()):
    if not maekawa(n, bits):
        return False
    arcs, pairs = problem(n, bits)
    ids = range(3*n)
    variables = {pair: 1 << i for i, pair in enumerate(combinations(ids, 2), 1)}

    def before(a, b):
        if a < b:
            return variables[a,b]
        return variables[b,a] ^ 1

    parity = [before(a,c) ^ before(a,d) ^ before(b,c) ^ before(b,d)
              for a,b,c,d in pairs]
    directions = [(a,b,None) for a,b in extra] + arcs
    while True:
        reach = close(n, directions, pairs)
        if reach is None:
            return False
        fixed = [before(a,b) ^ 1 for a in ids for b in ids if reach[a] >> b & 1]
        basis = reduce_basis(parity + fixed)
        if basis is None:
            return False
        added = []
        for (a,b), mask in variables.items():
            row = basis.get(mask.bit_length()-1)
            if row == mask or row == (mask ^ 1):
                x,y = (a,b) if row & 1 else (b,a)
                if not (reach[x] >> y & 1):
                    added.append((x,y,None))
        if not added:
            return True
        directions.extend(added)


def strip_chains(n, bits):
    arcs,_ = problem(n, bits)
    orders = []
    for start in [0,n]:
        cells = range(start,start+2*n)
        edges = [e for e in arcs if e[0] in cells and e[1] in cells]
        orders.append(list(valid_orders(cells,edges)))
    for u in orders[0]:
        for v in orders[1]:
            if [x for x in u if n <= x < 2*n] == [x for x in v if n <= x < 2*n]:
                yield list(zip(u,u[1:])) + list(zip(v,v[1:]))


if __name__ == '__main__':
    print('unrestricted six-column relaxation:', affine_test(6, LABELS))
    print('relaxation on each compatible pair of strip orders:',
          [affine_test(6,LABELS,chains) for chains in strip_chains(6,LABELS)])
