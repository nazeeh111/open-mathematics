"""Stress the dimension test away from a single long permutation cycle."""
from random import Random
from check import test
from stress import distance, reset_distance


def connected(n, letters):
    for s in range(n):
        seen = {s}
        for _ in range(n):
            seen.update({a[i] for a in letters for i in seen})
        if len(seen) < n:
            return False
    return True


def run():
    rng = Random(556)
    for n in (7, 8, 9, 10, 11):
        hits = 0
        for _ in range(20000):
            first = rng.randrange(1,4)
            second = rng.randrange(first+1,n)
            b = list(range(n))
            for start, end in ((0,first), (first,second), (second,n)):
                b[start:end] = [*range(start+1,end), start]
            a = [0,*range(n)]
            a.remove(rng.randrange(1,n))
            rng.shuffle(a)
            if a[0] == b[0] == 0:
                continue
            d = distance(n,[a,b])
            if d is None or d <= n or reset_distance(n,[a,b]) is None:
                continue
            if not connected(n,[a,b]):
                continue
            hits += 1
            if test([a,b],0)[1] is None:
                print('certificate failed', n, a, b, d)
                break
            if hits == 50:
                break
        print(n, hits, flush=True)


if __name__ == '__main__':
    run()
