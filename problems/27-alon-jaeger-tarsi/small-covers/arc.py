"""Check the four-cap partition of every eligible eight-point set in PG(2,5)."""
from itertools import combinations, product


def normalized(p):
    inverse = pow(next(a for a in p if a), -1, 5)
    return tuple(a*inverse % 5 for a in p)


def check():
    points = sorted({normalized(v) for v in product(range(5), repeat=3) if any(v)})
    lines = [sum(1<<i for i,p in enumerate(points) if sum(a*b for a,b in zip(h,p)) % 5 == 0)
             for h in points]
    frame = tuple(points.index(p) for p in ((1,0,0),(0,1,0),(0,0,1),(1,1,1)))
    count = 0
    low, high = 35, 0
    for more in combinations([i for i in range(len(points)) if i not in frame],4):
        labels = frame + more
        union = sum(1<<i for i in labels)
        sections = [union & line for line in lines]
        if any(s.bit_count() > 3 for s in sections):
            continue
        triples = [s for s in sections if s.bit_count() == 3]
        good = 0
        parts = []
        for rest in combinations(labels[1:],3):
            part = sum(1<<i for i in (labels[0],*rest))
            if all(0 < (part & tr).bit_count() < 3 for tr in triples):
                good += 1
                parts.append(part)
        if good == 0:
            raise ValueError('Eight-point set admits no partition')
        # For the rank-eight argument we need two partitions related
        # by one exchange, allowing for complementation of the parts.
        if not any((a ^ b).bit_count() in (2, 6) for a,b in combinations(parts, 2)):
            raise ValueError("No one-exchange pair of partitions")
        count += 1
        low, high = min(low,good), max(high,good)
    if (count,low,high) != (6690,4,19):
        raise ValueError('Unexpected classification counts')
    print(f'{count} frame-normalized sets; {low} to {high} unordered four-cap partitions each')


if __name__ == '__main__':
    check()
