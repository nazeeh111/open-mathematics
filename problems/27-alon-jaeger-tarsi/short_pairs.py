"""Local restrictions on a vector of weight two with image of weight four in F5."""
from itertools import product, combinations
from collections import Counter


def in_line(h, x, y):
    return any(all((z - a - t*(b-a)) % 5 == 0 for z,a,b in zip(h,x,y)) for t in range(5))


def survivors():
    unit = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    counts = Counter()
    for t in product(range(5), repeat=4):
        choices = [[(u,v) for u,v in product(range(5),repeat=2) if (k*u+(1-k)*v)%5 == 1] for k in t]
        for cols in product(*choices):
            u,v = map(tuple,zip(*cols))
            if sum(u)%5 != 1 or sum(v)%5 != 1:
                continue
            counts['normalized'] += 1
            left = [1,0,*t]
            right = [u,v,*unit]
            total = tuple((a+b+1)%5 for a,b in zip(u,v))
            if any(left[i] != left[j] and right[i] != right[j] and
                   not in_line(total,right[i],right[j]) for i,j in combinations(range(6),2)):
                continue
            counts['surviving'] += 1
            if counts['surviving'] == 1:
                print('survivor',t,cols)
    return counts


if __name__ == '__main__':
    result = survivors()
    if result != Counter(normalized=15500):
        raise ValueError(f'Unexpected local restrictions: {result}')
    print('15,500 normalized arrays checked; zero survivors')
