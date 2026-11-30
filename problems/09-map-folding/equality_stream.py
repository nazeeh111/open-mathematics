"""Emit the three-row equality family or check small instances with CaDiCaL."""
import argparse
from itertools import combinations, product
import subprocess

from closure import problem
from strip_join import hinges


def column_records(word):
    """First column's two seams, then (three ribs, two new seams) per vertex."""
    seam = 1  # Morgan fixes the first horizontal crease as a valley.
    yield (seam, 0)
    for direction in word:
        if direction not in 'NESW':
            raise ValueError('expected Justin vertex letters N, E, S, W')
        majority = seam ^ (direction == 'W')
        top = majority ^ (direction == 'N')
        middle = majority ^ (direction == 'S')
        seam = majority ^ (direction == 'E')
        yield top, middle, 1-middle, seam, 0


def encode(u, v, tail=None, *, midpoint=False):
    if len(u) != len(v) or set(u+v) - {'N','S'}:
        raise ValueError('expected two equal-length N/S strings')
    m = len(u)
    if tail is None:
        tail = 2*m+1
    if tail < 2*m+1:
        raise ValueError('the proved family requires tail length at least 2m+1')
    word = u+'E'+v+'W'+'N'*tail
    records = list(column_records(word))
    if midpoint:
        # Left padding on the two-row map, followed by the uniform third row.
        cut = m + 1
        added = len(records) - 2*cut
        first_seam = records[0][0]
        first = (first_seam ^ (added % 2), 0)
        padding = [(0,0,1,first_seam ^ (remaining % 2),0)
                   for remaining in reversed(range(added))]
        records = [first, *padding, *records[1:]]
    return encode_records(records)


def encode_word(word):
    return encode_records(list(column_records(word)))


def encode_records(records):
    n = len(records)
    labels = {}
    for c,record in enumerate(records):
        labels[c,c+n], labels[c+n,c+2*n] = record[-2:]
        if c:
            for r, value in enumerate(record[:3]):
                right = r*n+c
                labels[right-1,right] = value
    bits = ''.join(str(labels[a,b]) for a,b,_ in hinges(3,n))
    return n,bits


def disjointness(x, y, extra=0):
    if len(x) != len(y) or set(x+y) - {'0','1'} or extra < 0:
        raise ValueError('expected two equal-length bit strings and nonnegative extra')
    def block(stops):
        return ''.join('N' + ('SN' if h in stops else '') for h in range(1,5))
    a = ''.join(block({1 if bit=='0' else 2}) for bit in x)
    b = ''.join(block({1, 2 if bit=='0' else 3}) for bit in y)
    return encode_word(a[::-1]+'E'+b+'W'+'N'*(len(a)+len(b)+1+extra))


def sat_check(binary, n, bits):
    """Direct SAT oracle: a transitive tournament respecting all hinge rules."""
    size = 3*n
    var = {p:i for i,p in enumerate(combinations(range(size),2),1)}
    def before(a,b):
        return var[a,b] if a<b else -var[b,a]
    clauses = []
    for a,b,c in combinations(range(size),3):
        x,y,z = before(a,b),before(b,c),before(c,a)
        clauses.extend([(-x,-y,-z),(x,y,z)])
    arcs, pairs = problem(n,bits)
    clauses.extend((before(a,b),) for a,b,_ in arcs)
    for a,b,c,d in pairs:
        for i,j,k,l in [(a,c,b,d),(c,a,d,b)]:
            clauses.append((-before(i,j),-before(j,k),-before(k,l)))
    dimacs = [f'p cnf {len(var)} {len(clauses)}']
    dimacs.extend(' '.join(map(str,cs))+' 0' for cs in clauses)
    run = subprocess.run([binary,'-q'], input='\n'.join(dimacs)+'\n', text=True,
                         stdout=subprocess.PIPE, check=False)
    if run.returncode not in (10,20):
        raise RuntimeError(f'CaDiCaL returned {run.returncode}')
    return run.returncode == 10


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('words', nargs='*', metavar='NS_WORD')
    parser.add_argument('--check', metavar='CADICAL', help='path to the SAT executable')
    parser.add_argument('--disjointness', action='store_true', help='use the set-disjointness family on binary words')
    parser.add_argument('--max-length', type=int, default=2)
    parser.add_argument('--midpoint', action='store_true', help='pad equality inputs so the designated cut is the midpoint')
    args = parser.parse_args()
    if args.midpoint and args.disjointness:
        parser.error('--midpoint applies to the equality construction')
    if args.check:
        if args.words or args.max_length < 0:
            parser.error('use --check with a nonnegative maximum and no word arguments')
        for m in range(args.max_length+1):
            alphabet = '01' if args.disjointness else 'NS'
            words = [''.join(x) for x in product(alphabet, repeat=m)]
            accepted = 0
            for u,v in product(words, repeat=2):
                n,bits = disjointness(u,v) if args.disjointness else encode(u,v,midpoint=args.midpoint)
                actual = sat_check(args.check,n,bits)
                wanted = all(a != b or a == '0' for a,b in zip(u,v)) if args.disjointness else u == v[::-1]
                if actual != wanted:
                    raise AssertionError((u,v,actual))
                accepted += actual
            print(f'm={m}, n={n}: {accepted} yes, {4**m-accepted} no', flush=True)
    elif len(args.words) == 2:
        n,bits = disjointness(*args.words) if args.disjointness else encode(*args.words,midpoint=args.midpoint)
        print(n,bits)
    else:
        parser.error('supply two words or --check CADICAL')
