"""Exercise the reconstruction, then independently challenge its certificates."""
import argparse
from itertools import product
from random import Random
from check import labels
from cubic import station_pair
from witness import construct, verify, require

COUNTS = (None, 1, 4, 16, 64, 252, 982, 3780, 14416, 54516, 204728, 764214)

def check_one(word, first):
    raw = labels(word,first)
    log = []
    ranks = construct(raw,log)
    if ranks is None:
        require(station_pair(word) is None, 'missing witness for '+word)
        return False
    n = len(word)+1
    require(verify(raw,ranks), 'verification failed')
    require(not verify(raw,[ranks[0],ranks[0]]), 'accepted duplicate ranks')
    # A single changed crease disagrees with the same order.
    k = n-1
    changed = raw[:k]+str(1-int(raw[k]))+raw[k+1:]
    require(not verify(changed,ranks), 'accepted a changed comparison')
    flipped = raw.translate(str.maketrans('01','10'))
    reverse = [[2*n-1-i for i in row] for row in ranks]
    require(verify(flipped,reverse),'global reflection failure')
    points=sorted(i for event in log for i in event['points'])
    require(points==list(range(n+1)) and not log[-1]['active'], 'sweep lost a junction')
    return True


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--width',type=int,choices=range(1,12),default=6)
    args=cli.parse_args()
    for raw in ('','nonbits','00','000','0000','0000010001001','1000010000001'):
        require(construct(raw) is None, 'malformed or infeasible input accepted')
    require(construct('1110101111010')==[[4,3,5,0,9],[1,2,6,7,8]], 'Figure 1')
    example = '0000010111101010111101110010'
    require(construct(example)==[[1,18,9,14,13,12,15,8,19,0],
                                  [2,5,6,17,10,11,16,7,4,3]],'Figure 6')
    for n in range(1,args.width+1):
        ok = 0
        for i,chars in enumerate(product('NESW',repeat=n-1)):
            word=''.join(chars)
            ok += check_one(word, str(i%2))
        require(ok==COUNTS[n], f'count mismatch n={n}')
        print(f'n={n} checked={4**(n-1)} yes={ok} no={4**(n-1)-ok}',flush=True)
    rng = Random(1307)
    for n in (12,24,48,72):
        words=['E'*(n-1),'W'*(n-1),'NS'*(n//2-1)+'N',
               'N'*(n-1), 'W'*(n//2)+'E'*(n//2-1)]
        for _ in range(10):
            words += [''.join(rng.choices('NESW',k=n-1))]
        ok = sum(check_one(w,str(i%2)) for i,w in enumerate(words))
        print('longer inputs',n,len(words),ok,flush=True)
