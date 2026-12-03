"""First-order Koszul constraints on possibly nonintegral residual terms."""
import itertools
import random
from functools import reduce
from operator import xor

from specialization import audit, rank
from mod4 import HERE, NAMES, indices, linear_system


def kernel(rows, n):
    basis = {}
    for row in rows:
        while row:
            p = row.bit_length()-1
            if p not in basis:
                basis[p] = row
                break
            row ^= basis[p]
    output = []
    for f in sorted(set(range(n))-set(basis)):
        x = 1 << f
        for p,b in sorted(basis.items()):
            if (b&x).bit_count()%2:
                x |= 1 << p
        output.append(x)
    return output


def projected(a,proj):
    return sum((((a&p).bit_count()&1)<<j) for j,p in enumerate(proj))


def saturated(terms,axis,proj):
    # F2 cross-product matrix has off-diagonal entries (c,b,a).
    cols = [0]*48
    for term in terms:
        a = projected(term[axis],proj)
        b,c = term[(axis+1)%3],term[(axis+2)%3]
        for t in range(3):
            col = 0
            for h in range(3):
                if h != t and a >> (3-h-t) & 1:
                    col |= c << (16*h)
            for j in indices(b):
                cols[16*t+j] ^= col
    return rank(cols) == 2*len(terms)


def constraints(terms,axis,rng):
    accepted = []
    for attempt in range(200):
        proj = [rng.getrandbits(16) for i in range(3)]
        if saturated(terms,axis,proj):
            accepted.extend(proj)
            if rank(accepted) == 16:
                break
    if rank(accepted) != 16:
        return []
    factors = list(zip(*terms))
    tests = [None]*3
    tests[axis] = [1<<i for i in range(16)]
    for a in range(3):
        if a != axis:
            tests[a] = kernel(factors[a],16)
    return itertools.product(*tests)


def contradiction(terms,rows,rhs,seed):
    equations = [r<<1 | b for r,b in zip(rows,rhs)]
    basis = {}
    rng = random.Random(seed)
    for axis in range(3):
        for a,b,c in constraints(terms,axis,rng):
            row = reduce(xor,(equations[256*i+16*j+k] for i in indices(a)
                              for j in indices(b) for k in indices(c)),0)
            while row>1:
                p = row.bit_length()-1
                if p not in basis:
                    basis[p] = row
                    break
                row ^= basis[p]
            if row == 1:
                return True
    return False


if __name__ == '__main__':
    table = [[int(x,16) for x in l.split()] for l in (HERE/'binary.txt').read_text().splitlines()]
    totals = []
    for s,name in enumerate(NAMES):
        terms = [row[3*s:3*s+3] for row in table]
        rows,rhs = linear_system(terms)
        _,exceptions = audit(terms,5)
        untreated = []
        for f in exceptions:
            subset = [terms[i] for i in f]
            if not contradiction(subset,rows,rhs,sum(1<<i for i in f)):
                untreated.append(f)
        print(name, len(exceptions), 'exceptions;', len(untreated), 'unresolved', flush=True)
        assert not untreated, (name, untreated)
        totals.append(len(exceptions))
    assert totals == [21,4,6,15,0]
