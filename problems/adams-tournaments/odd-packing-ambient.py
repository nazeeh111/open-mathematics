"""Directly recount module reversals with two exterior classes, each of size two."""
from itertools import combinations
from triangle_drift import cycle_counts


def graph(n, code):
    rows = [0]*n
    for i,(u,v) in enumerate(combinations(range(n),2)):
        if code >> i & 1:
            u,v = v,u
        rows[u] |= 1 << v
    return rows


def flip(rows,u,v):
    other = rows.copy()
    other[u] ^= 1 << v
    other[v] ^= 1 << u
    return other


def exterior_paths(rows):
    def visit(last, used):
        return int(last >= 2) + sum(visit(j,used | {j}) for j in range(4)
                                    if j not in used and rows[last] >> j & 1)
    return sum(visit(i,{i}) for i in (0,1))


def run():
    checked = 0
    for m in (2,3,4,5):
        for seed in range(1 << min(4,m*(m-1)//2)):
            core = graph(m,seed*37)
            old = cycle_counts(core)
            for code in range(0,64,9):
                exterior = graph(4,code)
                b = exterior_paths(exterior)
                rows = [r | (3 << m) for r in core]
                rows += [(r << m) | (((1 << m)-1) if i >= 2 else 0)
                         for i,r in enumerate(exterior)]
                total = sum(cycle_counts(rows))
                for u,v in combinations(range(m),2):
                    new = cycle_counts(flip(core,u,v))
                    correction = 2*b*(new[m]-old[m]) if m%2 else 0
                    delta = sum(cycle_counts(flip(rows,u,v)))-total
                    assert (delta-sum(new)+sum(old)-correction)%4 == 0
                    checked += 1
    print('ambient congruence checks',checked)


def reflected():
    # 3,4 are exchanged by the reflection outside the marked triangle.
    core = [2,4,1,1 << 4,0]
    for i in range(3):
        a,b = (3,4) if i == 0 else (4,3)
        core[i] |= 1 << a
        core[b] |= 1 << i
    for code in range(64):
        exterior = graph(4,code)
        rows = [r | (3 << 5) for r in core]
        rows += [(r << 5) | (31 if i >= 2 else 0) for i,r in enumerate(exterior)]
        for u in range(3):
            v = (u+1)%3
            one = rows.copy()
            for i in range(3):
                if i != u:
                    one[i] ^= 1 << ((i+1)%3)
            # With only the chosen triangle arc retained, its reversal has
            # zero change by the pairing of cycles using no second triangle arc.
            after = flip(rows,u,v)
            no_second_loss = [a-b for a,b in zip(cycle_counts(one),cycle_counts(flip(one,u,v)))]
            assert not any(no_second_loss)
            shared = rows.copy()
            shared[u] ^= 1 << v
            one_shared = one.copy()
            one_shared[u] ^= 1 << v
            expected = [a-b-c+d for a,b,c,d in zip(cycle_counts(rows),cycle_counts(shared),
                                                     cycle_counts(one),cycle_counts(one_shared))]
            assert expected == [a-b for a,b in zip(cycle_counts(rows),cycle_counts(after))]
    print('reflected module length profiles verified for 192 ambient flips')


if __name__ == '__main__':
    run()
    reflected()
