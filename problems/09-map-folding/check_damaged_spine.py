"""Check the spine bound and reconstructed certificates against actual stacks."""
from itertools import product

from damaged_spine import Plan, certificate, plan, solve
from short_seam_runs import both_extremes, labels_of
from strip_join import hinges, orders
from longitudinal_code import valid_order
from closure import problem


def verify_spine(n, data):
    def longest(word):
        reach = [1<<v for v in range(3*n)]
        for (a,b,_),bit in zip(hinges(3,n),word):
            if int(bit)^((a//n+a%n)%2):
                a,b = b,a
            reach[a] |= 1<<b
        for v in range(3*n):
            for u,row in enumerate(reach):
                if row>>v&1:
                    reach[u] |= reach[v]
        length = []
        for j in range(n):
            length.append(1+max((length[i] for i in range(j) if reach[n+i]>>(n+j)&1),default=0))
        return max(length),reach
    best,reach = longest(data.labels)
    assert len(data.spine)==best
    assert all(i<j and reach[n+i]>>(n+j)&1 for i,j in zip(data.spine,data.spine[1:]))
    assert longest(data.labels.translate(str.maketrans('01','10')))[0]<=best


def check(n,stack,cache):
    bits = labels_of(n,stack)
    if bits not in cache:
        cache[bits] = plan(n,bits)
        assert cache[bits] is not None
        verify_spine(n,cache[bits])
    data = cache[bits]
    assert data is not None
    order = stack if data.labels==bits else stack[::-1]
    certificate(n,order,data)
    return data


def delayed_pair(n):
    """One length-three run; two late physical cells appear in middle gap one."""
    strip = []
    i = n-6
    for j in range(n):
        if j in (i,i+1):
            strip.append(n+j)
        else:
            strip.extend((n+j,j) if j%2==0 else (j,n+j))
        if j==0:
            strip.extend((i+1,i))
    return tuple(z for v in strip for z in ((v,) if v<n else
                 ((v,v+n) if (v-n)%2==0 else (v+n,v))))


def main():
    for n in range(1,5):
        cache = {}
        count = 0
        for stack in orders(3,n):
            check(n,stack,cache)
            count += 1
        if n<=3:
            for bits in product('01',repeat=5*n-3):
                word = ''.join(bits)
                assert solve(n,word)==(word in cache)
        print(f"Width {n}: {count} stacks on {len(cache)} feasible inputs.")
    n = 4
    order = (0,2,6,4,5,9,8,10,11,7,3,1)
    assert check(n,order,{}).spine==(0,1,3)
    for n in (20,60,100):
        order = delayed_pair(n)
        assert valid_order(order,problem(n,labels_of(n,order))[0])
        data = check(n,order,{})
        assert len(data.spine)==n and len(data.centers)==1
    for k in (3,8):
        order = both_extremes(k)
        n = len(order)//3
        data = check(n,order,{})
        # Stress the region argument with deliberately omitted internal spine cells.
        spine = tuple(j for j in data.spine if j%9!=5)
        damaged = (set(range(n))-set(spine)) | data.centers | {0,n-1}
        near = {j for i in damaged for j in range(max(0,i-3),min(n,i+4))}
        removed = {r*n+j for r in (0,2) for j in near} | {n+j for j in set(range(n))-set(spine)}
        slabs = 1+sum(b!=a+1 for a,b in zip(spine,spine[1:]))
        certificate(n,order,Plan(data.labels,spine,data.centers,removed,
                    2*(9*(2*slabs+1)+2*len(removed))))
    print("Checked a bypassed middle cell, punctured spines and remote pairs through width 100.")


if __name__=='__main__':
    main()
