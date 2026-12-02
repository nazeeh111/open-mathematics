"""Emit verified binary witnesses and identify the finite exclusions needed up to a bound."""
from argparse import ArgumentParser
from deflate import turyn
from near_interval import PAIRS


def masks(pair):
    return tuple(sum((ch=='-')<<i for i,ch in enumerate(row)) for row in pair)


def rows(pair,n):
    return [''.join('-' if x>>i&1 else '+' for i in range(n)) for x in pair]


def verify(pair,n):
    a,b=([1 if c=='+' else -1 for c in row] for row in rows(pair,n))
    for k in range(1,n):
        if sum(a[i]*a[i+k]+b[i]*b[i+k] for i in range(n-k)):
            raise ValueError(f'nonzero ordinary correlation at length {n}, lag {k}')


def possible(n):
    if n==1:return True
    if n%2:return False
    return all(n % d for d in range(3,n+1,4))


def run(limit,show_rows):
    seeds={2:masks(('++','+-')),10:masks(PAIRS[1]),26:masks(PAIRS[2])}
    witnesses={1:(0,0)}
    for n in range(1,limit+1):
        if n not in witnesses:continue
        pair=witnesses[n];verify(pair,n)
        if show_rows:
            print(n,*rows(pair,n))
        for d,seed in seeds.items():
            if n*d<=limit and n*d not in witnesses:
                witnesses[n*d]=turyn(pair,seed,n,d)
    print('witness lengths',sorted(witnesses))
    print('outside-family lengths requiring a finite exclusion',
          [n for n in range(2,limit+1) if n not in witnesses and possible(n)])


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('limit',type=int)
    cli.add_argument('--rows',action='store_true')
    args=cli.parse_args()
    if args.limit<1:cli.error('limit must be positive')
    run(args.limit,args.rows)
