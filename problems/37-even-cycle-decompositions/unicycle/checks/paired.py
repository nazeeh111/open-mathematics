"""Exhaustively compare paired-tree forms against direct branch feasibility."""
if not __debug__: raise ValueError('run with assertion checking')
from audit import PAIRS, vertex, paired_cases, suppressed, product, BITS
from functools import reduce
from operator import xor

# An arrival on the parent edge has crossed a weight-one edge. Enumerate
# the valid child states at a vertex for each possible parent arrival.
rules = [[triple for triple in product(range(4),repeat=3)
          if vertex([PAIRS[i] for i in triple] + [(layer,bit^1)])]
         for layer,bit in PAIRS]

def all_cases(n):
    # One bit of each Python integer per full assignment of (h_x,y_x) on
    # the paired vertices. Bitwise intersections implement simultaneous
    # assignments with independent choices below each input edge.
    width = 4**n
    full = (1<<width)-1
    masks = [sum(1<<a for a in range(width) if a&(1<<k)) for k in range(2*n)]
    h,y = masks[::2],masks[1::2]
    def form(coeff):
        return reduce(xor,(b for k,b in enumerate(y) if coeff>>k&1),0)
    def spoke(k):
        p,q = h[k],h[k]^y[k]
        return ((p,q),(full^p,p,full^q,q))
    def combine(inputs):
        ((a,A),(b,B),(c,C)) = inputs
        out = []
        for options in rules:
            possible = 0
            for i,j,k in options:
                possible |= A[i]&B[j]&C[k]
            out.append(possible)
        # Compare the stated basic recursion to those feasible arrivals.
        def differs(p,q):
            return (p[0]^q[0]) | (p[1]^q[1])
        distinct = differs(a,b)&differs(b,c)&differs(c,a)
        basic = tuple(a[j]^b[j]^c[j]^distinct^full for j in BITS)
        for j in BITS:
            assert (basic[j]&out[2*j+1] | (basic[j]^full)&out[2*j])==full
        return basic,out
    total = fixed = equal = 0
    for tree,pairs in paired_cases(n):
        q,z,m = map(form,suppressed(tree,pairs))
        inputs = [[] for _ in tree]
        for k,(u,v) in enumerate(pairs):
            inputs[u].append(spoke(k))
            inputs[v].append(spoke(k))
        for v in range(n-1,-1,-1):
            for w in tree[v]:
                inputs[v].append(combine(inputs[w]))
        (a,A),(b,B) = inputs[0]
        assert a[0]^a[1]==b[0]^b[1]==z
        # A different flag can be paired with the other branch unchanged
        # exactly where either layer admits both bits on one branch.
        change = (A[0]&A[1]) | (A[2]&A[3]) | (B[0]&B[1]) | (B[2]&B[3])
        rigid = full^change
        assert ((a[0]^b[0]^full^m)&rigid)==0
        total += width
        fixed += rigid.bit_count()
        equal += (rigid&m).bit_count()
    print('paired order',n,'assignments',total,'nonadjustable',fixed,
          'nonadjustable with equal inputs',equal)

for n in (4,6):
    all_cases(n)
