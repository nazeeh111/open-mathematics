"""Generate equal-width minimal forbidden column factors and verify them with SAT."""
import argparse
from itertools import product
from math import comb

from equality_stream import encode_word, sat_check
from strip_join import hinges


def nonpositive(w):
    height = 0
    for step in w:
        height += 1 if step == 'N' else -1
        if height > 0:
            return False
    return True


def obstruction(w):
    if not w or set(w) - {'N','S'} or not nonpositive(w):
        raise ValueError('expected a nonempty N/S walk with all prefix heights at most zero')
    return 'N' + w[1:] + 'E' + w[::-1] + 'WN'


def restrict_columns(n, bits, first, stop):
    """Keep all rows and the half-open column interval [first,stop)."""
    width = stop-first
    source = {(a,b): bit for (a,b,_),bit in zip(hinges(3,n),bits)}

    def old(v):
        row,col = divmod(v,width)
        return row*n + first + col

    return width,''.join(source[old(a),old(b)] for a,b,_ in hinges(3,width))


def census(m, binary):
    assignments = set()
    for steps in product('NS',repeat=m):
        w = ''.join(steps)
        if not nonpositive(w):
            continue
        word = obstruction(w)
        n,bits = encode_word(word)
        assert n == 2*m+4 and bits not in assignments
        assignments.add(bits)
        prefix = restrict_columns(n,bits,0,n-1)
        suffix = restrict_columns(n,bits,1,n)
        assert prefix == encode_word(word[:-1]) and suffix == encode_word(word[1:])
        assert not sat_check(binary,n,bits)
        assert sat_check(binary,*prefix) and sat_check(binary,*suffix)
    assert len(assignments) == comb(m,m//2)
    print(f'{2*m+4} columns: {len(assignments)} distinct obstructions, both end deletions fold',
          flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--word',help='print the Justin word, width and full MV assignment')
    parser.add_argument('--check',help='path to a CaDiCaL binary')
    parser.add_argument('--through',type=int,default=4,help='maximum walk length for the census')
    args = parser.parse_args()
    if args.word is not None:
        s = obstruction(args.word)
        print(s,*encode_word(s))
    if args.check:
        if args.through < 1:
            parser.error('--through must be positive')
        for length in range(1,args.through+1):
            census(length,args.check)
    if args.word is None and not args.check:
        parser.error('supply --word or --check')
