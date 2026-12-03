"""Direct linkage counts when neutral vertices beat or lose to both triples."""
from itertools import combinations, product


def counts(rows, labels):
    n = len(rows)
    paths = [[0]*4 for _ in range(1<<n)]
    def visit(first,last,mask):
        for i in (0,1):
            for j in (0,1):
                if labels[first] & (1<<i) and not labels[last] & (1<<(1-j)):
                    paths[mask][2*i+j] += 1
        left = rows[last] & ~mask
        while left:
            bit = left & -left
            left -= bit
            visit(first,bit.bit_length()-1,mask|bit)
    for i in range(n):
        visit(i,i,1<<i)
    # Full-support signed excess, with endpoint columns in preserving order.
    full = (1<<n)-1
    return sum(p[0]*paths[full^m][3]-p[1]*paths[full^m][2] for m,p in enumerate(paths))


if __name__ == '__main__':
    tested = 0
    for mask in range(64):
        rows = [0]*4
        for bit,(i,j) in enumerate(combinations(range(4),2)):
            a,b = (i,j) if mask >> bit & 1 else (j,i)
            rows[a] |= 1<<b
        for word in product((1,2),repeat=4):
            binary = counts(rows,word)
            # A neutral directed triangle dominates this arbitrary binary base.
            joined = [(1<<((i+1)%3)) | (15<<3) for i in range(3)]
            joined += [r<<3 for r in rows]
            assert counts(joined,(3,3,3)+word) == 6*binary
            tested += 1
    print("neutral triangle preceding a binary base",tested)
    for alphabet in ((0,1,2),(1,2,3)):
        for word in product(alphabet,repeat=4):
            colors = tuple(letter for letter in word for _ in range(2))
            assert counts([255 ^ ((1<<(i+1))-1) for i in range(8)],colors) >= 0
    print("three-type ordered words checked",2*3**4)
