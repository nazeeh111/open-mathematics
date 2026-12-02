"""Exact boundary changes in every transitive substitution of Paley(7) with bounded sizes."""
from itertools import product
from math import comb
from sys import argv

Q = 7
STEPS = (1, 2, 4)


def word_counts(cap, start, finish):
    """Count indirect paths by their vector of nonempty residual-block runs."""
    radix = cap+1
    size = radix**Q
    strides = [radix**i for i in range(Q)]
    end = [[0]*size for _ in range(Q)]
    result = [0]*size
    incoming = [[(j-d)%Q for d in STEPS] for j in range(Q)]
    for state in range(1,size):
        for j,stride in enumerate(strides):
            if not (state//stride)%radix:
                continue
            prev = state-stride
            if prev:
                a,b,c = incoming[j]
                count = end[a][prev]+end[b][prev]+end[c][prev]
            else:
                count = int(j in start)
            end[j][state] = count
            if j in finish:
                result[state] += count
    return result


def delta_table(cap):
    # Residual chains exclude source-tail 0 and target-head 1. In the reverse
    # direction these endpoints can connect to their own residual chains.
    forward = word_counts(cap, STEPS, {(1-d)%Q for d in STEPS})
    backward = word_counts(cap, {1}|{(1+d)%Q for d in STEPS},
                          {0}|{(-d)%Q for d in STEPS})
    table = [f-b for f,b in zip(forward,backward)]
    ways = [[sum((-1)**(r-j)*comb(r,j)*(j+1)**s for j in range(r+1))
             for r in range(s+1)] for s in range(cap+1)]
    radix = cap+1
    for axis in range(Q):
        stride = radix**axis
        for block in range(0,len(table),stride*radix):
            for offset in range(block,block+stride):
                line = table[offset:offset+stride*radix:stride]
                for s,coefficients in enumerate(ways):
                    table[offset+s*stride] = sum(c*w for c,w in zip(line,coefficients))
    return table


def main(cap):
    table = delta_table(cap)
    strides = [(cap+1)**i for i in range(Q)]
    maps = [tuple(strides[((k-i)*pow(d,-1,Q))%Q] for k in range(Q))
            for i in range(Q) for d in STEPS]
    best = [None]*(cap+1)
    counts = [0]*(cap+1)
    for sizes in product(range(1,cap+1),repeat=Q):
        # Pull back the capacities along k -> i + d*k. The endpoints
        # 0 and 1 each reserve one vertex for the distinguished arc.
        values = [table[sum(a*b for a,b in zip(sizes,mapping))-strides[0]-strides[1]]
                  for mapping in maps]
        change = min(values)
        height = max(sizes)
        counts[height] += 1
        if best[height] is None or change > best[height]:
            best[height] = change
        if change >= 0:
            raise RuntimeError(f"candidate {sizes}, boundary changes {values}")
    print("largest_block size_vectors largest_minimum_change")
    for h in range(1,cap+1):
        print(h,counts[h],best[h])


if __name__ == "__main__":
    main(int(argv[1]) if len(argv)>1 else 4)
