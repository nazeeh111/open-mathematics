"""All-edge changes in substitutions of regular tournaments into a cyclic triangle."""
from itertools import product
from math import prod
from random import Random
from triangle_drift import cycle_counts


def leaf(rows):
    n = len(rows)
    pred = [sum(1<<u for u in range(n) if rows[u] >> v & 1) for v in range(n)]
    limit = 1<<n
    h, mass = [1], [0]
    prev = [int(s == 0) for s in range(limit)]
    for k in range(1,n+1):
        dp = [[0]*n for _ in range(limit)]
        curr = [0]*limit
        for s in range(1,limit):
            if s.bit_count() < k:
                continue
            ends = s
            while ends:
                bit = ends & -ends
                v = bit.bit_length()-1
                ends -= bit
                r = s ^ bit
                val = prev[r]
                us = r & pred[v]
                while us:
                    u = us & -us
                    us -= u
                    val += dp[r][u.bit_length()-1]
                dp[s][v] = val
                curr[s] += val
        h.append(sum(curr))
        mass.append(sum(x*s.bit_count() for s,x in enumerate(curr)))
        prev = curr
    rooted = 0
    def paths(root,v,free):
        nonlocal rooted
        if rows[v] >> root & 1:
            rooted += 1
        opts = rows[v] & free
        while opts:
            b = opts & -opts
            opts -= b
            paths(root,b.bit_length()-1,free^b)
    for root in range(n):
        paths(root,root,(limit-1)^(1<<root))
    return tuple(h),tuple(mass),rooted


def triangle_stats(blocks):
    h, mass, rooted = zip(*blocks)
    ns = tuple(len(v)-1 for v in h)
    paths = 0
    root = sum(rooted)
    for k in range(max(ns)+1):
        if k and all(k<=n for n in ns):
            all_h = prod(w[k] for w in h)
            paths += 3*all_h
            num = sum(mass[i][k]*prod(h[j][k] for j in range(3) if j!=i)
                      for i in range(3))
            assert num % k == 0
            root += num//k
        for start in range(3):
            occ = [k]*3
            for end in (start,(start+1)%3):
                occ[end] += 1
                if all(a<=n for a,n in zip(occ,ns)):
                    paths += prod(w[a] for w,a in zip(h,occ))
    n = sum(ns)
    return paths,root,paths-n*(n+1)//2-2*root


def regular_samples(n):
    initial = [sum(1<<((u+d)%n) for d in range(1,n//2+1)) for u in range(n)]
    rows = initial[:]
    rng = Random(n)
    result = set()
    for it in range(9):
        result.add(leaf(tuple(rows)))
        if n>1:
            for _ in range(17*n):
                i,j,k = rng.sample(range(n),3)
                if rows[i]>>j&1 and rows[j]>>k&1 and rows[k]>>i&1:
                    rows[i] ^= (1<<j)|(1<<k)
                    rows[j] ^= (1<<k)|(1<<i)
                    rows[k] ^= (1<<i)|(1<<j)
    return sorted(result)


def compose(blocks):
    # G=(x+y+z+xy+yz+zx+3xyz)/(1-xyz) generates one quotient walk.
    # For k ordered walks compute G**k from G**(k-1) using this identity.
    hh, mm, _ = zip(*blocks)
    a,b,c = (len(w) for w in hh)
    u,v = b*c,c
    cells = a*b*c
    # For each state store valid predecessor offsets in the numerator of G.
    prior = []
    factors = []
    lengths = []
    for i,j,k in product(range(a),range(b),range(c)):
        offsets = []
        if i: offsets.append(u)
        if j: offsets.append(v)
        if k: offsets.append(1)
        if i and j: offsets.append(u+v)
        if j and k: offsets.append(v+1)
        if i and k: offsets.append(u+1)
        diag = u+v+1 if i and j and k else 0
        prior.append((offsets,diag,i+j+k))
        f,g,h = hh[0][i],hh[1][j],hh[2][k]
        factors.append(f*g*h)
        lengths.append(mm[0][i]*g*h + f*mm[1][j]*h + f*g*mm[2][k])
    prev = [0]*cells
    prev[0] = 1
    profile,occupied = [1],[0]
    for num in range(1,a+b+c-2):
        curr = [0]*cells
        h = mass = 0
        for idx,(offsets,diag,runs) in enumerate(prior):
            if runs < num:
                continue
            w = sum(prev[idx-d] for d in offsets)
            if diag:
                w += curr[idx-diag] + 3*prev[idx-diag]
            curr[idx] = w
            h += w*factors[idx]
            mass += w*lengths[idx]
        profile.append(h)
        occupied.append(mass)
        prev = curr
    p,z,_ = triangle_stats(blocks)
    assert profile[1] == p
    return tuple(profile),tuple(occupied),z


def check_profile(prof):
    h,mass,_ = prof
    return (all(h[k]**2 >= h[k-1]*h[k+1] for k in range(1,len(h)-1)),
            all(2*(mass[k]-k*h[k]) >= k*h[k+1] for k in range(1,len(h)-1)))


def main():
    # Independent expanded-vertex control for two levels of the directed triangle.
    h = leaf((2,4,1))
    out = tuple(1 << (3*(i//3)+(i+1)%3) |
                (7 << (3*((i//3+1)%3))) for i in range(9))
    assert compose((h,h,h)) == leaf(out)
    original = sum(cycle_counts(out))
    direct = 0
    for i,row in enumerate(out):
        for j in range(len(out)):
            if (row>>j)&1:
                modified = list(out)
                modified[i] ^= 1<<j
                modified[j] ^= 1<<i
                direct += sum(cycle_counts(modified)) - original
    assert direct == triangle_stats((h,h,h))[2]
    print('base_order distinct_profiles mixed_triples largest_all_edge_sum')
    for n in (3,5,7,9,11):
        options = regular_samples(n)
        assert all(check_profile(z) == (True,True) for z in options)
        best = max(triangle_stats(blocks)[2] for blocks in product(options,repeat=3))
        print(n,len(options),len(options)**3,best,flush=True)
    print('starting_order expanded_order all_edge_sum')
    # Highest levels only need the previously built profile of their inner block.
    for n,levels in [(3,4),(7,3),(11,2)]:
        h = regular_samples(n)[-1]
        for lev in range(levels):
            assert check_profile(h) == (True,True)
            blocks = (h,h,h)
            print(n,3*(len(h[0])-1),triangle_stats(blocks)[2],flush=True)
            if lev+1<levels:
                h = compose(blocks)


if __name__=='__main__':
    main()
