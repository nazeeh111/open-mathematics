"""Signed comparison for two disjoint paths in a two-colored tournament."""
from itertools import combinations, product


def counts(rows, colors):
    n = len(rows)
    paths = [[0]*4 for _ in range(1<<n)]
    def visit(start,last,mask):
        paths[mask][2*colors[start]+colors[last]] += 1
        left = rows[last] & ~mask
        while left:
            bit = left & -left
            left -= bit
            visit(start,bit.bit_length()-1,mask|bit)
    for i in range(n):
        visit(i,i,1<<i)
    # Sum possible second paths on every subset of the complement.
    sums = [p.copy() for p in paths]
    for i in range(n):
        for m in range(1<<n):
            if m >> i & 1:
                for t in (2,3):
                    sums[m][t] += sums[m^(1<<i)][t]
    full = (1<<n)-1
    changed = sum(p[1]*sums[full^m][2] for m,p in enumerate(paths))
    unchanged = sum(p[0]*sums[full^m][3] for m,p in enumerate(paths))
    return changed,unchanged


if __name__ == '__main__':
    # Three forward-ordered blocks, with arbitrary interiors of orders 3,2,3.
    sizes = (3,2,3)
    blocks = [b for b,size in enumerate(sizes) for _ in range(size)]
    pairs = list(combinations(range(len(blocks)),2))
    inner = [(i,j) for i,j in pairs if blocks[i] == blocks[j]]
    cases = 0
    for mask in range(1 << len(inner)):
        rows = [0]*len(blocks)
        for i,j in pairs:
            if (i,j) in inner and mask >> inner.index((i,j)) & 1:
                rows[j] |= 1 << i
            else:
                rows[i] |= 1 << j
        for labels in product((0,1),repeat=len(sizes)):
            c,u = counts(rows,[labels[b] for b in blocks])
            assert c <= u
            cases += 1
    print("ordered block exteriors checked",cases)
