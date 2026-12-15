#!/usr/bin/env python3
"""Check the five-letter theorem in frames/main.tex with integer masks.

Reads only the BPZ seed. No code from the 700-coordinate construction or
from the independent C++ enumeration is used.
"""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'data' / 'bpz_seed.json'
P = 7**5
ALL = (1 << P)-1


def require(test, what):
    if not test:
        raise ValueError(what)


def points(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b


def bits(xs):
    result = 0
    for x in xs:
        require(type(x) is int and 0 <= x < P and not (result >> x & 1), 'point list')
        result |= 1 << x
    return result


def digits(x):
    return tuple(x//7**i % 7 for i in range(5))


def pack(v):
    return sum((d % 7) * 7**i for i,d in enumerate(v))


@cache
def low(j,v):
    return sum(1<<x for x in range(P) if (x//(7**j))%7 < 7-v)


def move(m,j,v):
    v %= 7
    if not v:
        return m
    h = low(j,v)
    step = 7**j
    return ((m & h) << (v*step)) | ((m & ~h) >> ((7-v)*step))


@cache
def ball(x):
    m = 1 << x
    for j in range(5):
        m |= move(m,j,1) | move(m,j,-1)
    return m


def independent(xs):
    m = bits(xs)
    return all(ball(x) & m == 1<<x for x in xs)


def recover(seed):
    whole = seed['X']
    require(len(whole)==367 and independent(whole),'auxiliary code')
    z = bits(whole)
    pairs = sorted((h.bit_length()-1,x) for x in range(P) if not (z>>x & 1)
                   and (h := z & ball(x)).bit_count()==1)
    a,b = zip(*pairs)
    require(len(pairs)==len(set(a))==len(set(b))==10,'ten pairs')
    core = sorted(set(whole)-set(a))
    m = bits(core)
    free = [x for x in range(P) if not (ball(x) & m)]
    require(set(free)==set(a+b),'residual points')
    mate = []
    for i in range(10):
        require(ball(a[i]) & bits(free) == bits((a[i],b[i])), 'leaf in residual')
        close = ball(b[i]) & bits(free)
        rest = close ^ bits((a[i],b[i]))
        require(rest.bit_count()==1 and rest.bit_length()-1 in b, 'middle of residual')
        mate.append(b.index(rest.bit_length()-1))
    require(all(mate[mate[i]]==i and mate[i]!=i for i in range(10)), 'matching')
    # Every word with just one contact in the core must additionally
    # meet every legal completion on at least one of the five paths.
    paths = [[(a[i],a[j]),(a[i],b[j]),(b[i],a[j])]
             for i,j in enumerate(mate) if i<j]
    for x in range(P):
        if (m>>x&1) or (ball(x)&m).bit_count()!=1:
            continue
        require(any(all(ball(x)&bits(pair) for pair in path) for path in paths),
                'exchange moving a core word')
    return core, a, b, tuple(mate)


def motions(core,a,b):
    k = bits(core)
    @cache
    def starts(d):
        # Forbidden u are c+z with c in the core, z and z+d both ternary.
        bad = k
        for j,step in enumerate(d):
            require(step in (0,1,6), 'nonedge')
            prev = bad
            if step!=1:
                bad |= move(prev,j,1)
            if step!=6:
                bad |= move(prev,j,-1)
        return ALL ^ bad

    for i,axes in enumerate(permutations(range(5))):
        for sig in range(32):
            signs = tuple(-1 if sig>>j&1 else 1 for j in range(5))
            def lin(p):
                v = digits(p)
                return tuple(v[h]*s % 7 for h,s in zip(axes,signs,strict=True))
            # Bit j marks a translation that fails at most 0, 1, 2 or 3
            # of the tests performed so far, respectively.
            u,v,w,z = ALL,ALL,ALL,ALL
            for x,y in zip(a,b,strict=True):
                p,q = lin(x),lin(y)
                ok = starts(tuple((s-r)%7 for r,s in zip(p,q,strict=True)))
                for j,r in enumerate(p):
                    ok = move(ok,j,-r)
                u,v,w,z = u&ok, (v&ok)|u, (w&ok)|v, (z&ok)|w
                if not z:
                    break
            require(z==u,'some survivor fails a test')
            for t in points(z):
                offset = digits(t)
                def transform(x):
                    return pack(r+s for r,s in zip(lin(x),offset,strict=True))
                yield 32*i+sig,t,transform


def signature(component,h,v):
    return (tuple(sorted(component)),tuple(sorted(h)),tuple(sorted(v)))


def reflected(x):
    p,q,r,s,t=digits(x)
    return pack((4-p,-q,4-r,-s,4-t))


def pose_tests(core,a,b,group):
    """Recover the larger common domain and test independently placed inputs."""
    C=set(core)
    R=set(a+b)
    other={reflected(p) for p in C}
    J=C&other
    L=C-J
    D=other-J
    require(len(J)==342 and {reflected(p) for p in R}==R, 'reflection')
    bits_J=bits(J)
    free={x for x in range(P) if not ball(x)&bits_J}
    require(free==L|D|R and len(free)==50,'fifty vertices')
    ring=L|D
    require(all((ball(p)&bits(free)).bit_count()==3 and not ball(p)&bits(R)
                for p in ring),'ring degrees')
    reached={min(ring)}
    while True:
        next_set={y for y in ring if ball(y)&bits(reached)}
        if next_set==reached:
            break
        reached=next_set
    require(reached==ring,'connected cycle')
    require((367**2+165**2)*1000**10>3318**10,'intersection threshold')
    require(3318**3 + 7000*3318**2 - 49000000*3318 + 49000000000>0, 'theta ceiling')
    for h in group:
        require({h[x] for x in other}==other and {h[x] for x in R}==R, 'stabilizer action')

    # Work with signed, 1-based permutations. Quotient on both sides by
    # affine symmetries already checked to fix C, its reflection and R.
    def compose(v,w):
        return tuple((1 if x>0 else -1)*w[abs(x)-1] for x in v)
    def linear(v,x):
        z=digits(x)
        return pack((1 if i>0 else -1)*z[abs(i)-1] for i in v)
    def add(x,y):
        return pack(a0+b0 for a0,b0 in zip(digits(x),digits(y),strict=True))
    def negative(x):
        return pack(-v for v in digits(x))
    all_maps={tuple((-1 if z>>i&1 else 1)*ax for i,ax in enumerate(axes))
              for axes in permutations(range(1,6)) for z in range(32)}
    basis=[7**i for i in range(5)]
    fix=[]
    for h in group:
        ok=[v for v in all_maps if all(add(linear(v,i),h[0])==h[i] for i in basis)]
        require(len(ok)==1,'linear part')
        fix+=ok
    require(len(set(fix))==5 and len(all_maps)==3840,'symmetry sizes')
    require(all(compose(u,v) in fix for u in fix for v in fix),'closed group')
    # Compute all translation overlaps by a difference histogram. The
    # two small tables implement digitwise addition without carries.
    low=[[add(i,j) for j in range(49)] for i in range(49)]
    high=[[49*add(i,j) for j in range(343)] for i in range(343)]
    U=C|R
    one=[(p%49,p//49) for p in U]
    counts=Counter()
    classes=0
    while all_maps:
        v=min(all_maps)
        orbit={compose(u,compose(v,w)) for u in fix for w in fix}
        require(orbit<=all_maps,'double cosets')
        all_maps-=orbit
        classes+=1
        hist=[0]*P
        for z in U:
            r=negative(linear(v,z))
            x,y=low[r%49],high[r//49]
            for i,j in one:
                hist[x[i]+y[j]]+=1
        for t,w in enumerate(hist):
            if w>=202:
                counts[w]+=len(orbit)
            if w>=203:
                def image(s):
                    return {add(linear(v,r),t) for r in s}
                require(image(R)==R and image(C)==(C if w==377 else other),'large overlap')
    require(counts==Counter({377:5,362:5,202:25}),'overlap tail')

    # In the reflected case every point of L lies on one side, every
    # point of D on the other. Place these sets relative to an auxiliary
    # code containing C. Reject all translations that produce a double hit.
    conflicts=[(u,v) for u in sorted(L) for v in sorted(D) if ball(u)>>v&1]
    require(len(conflicts)==30,'cycle edges')
    c_mask=bits(C)
    @cache
    def allowed(diff):
        z=c_mask
        for j,w in enumerate(diff):
            require(w in (0,1,6),'cycle displacement')
            x=z
            if w!=1:z|=move(x,j,1)
            if w!=6:z|=move(x,j,-1)
        return ALL^z
    def zone(xs):
        x=bits(xs)
        for j in range(5):
            x |= move(x,j,1)|move(x,j,-1)
        return x
    remain=0
    for axes in permutations(range(5)):
        for sig in range(32):
            def vec(p):
                z=digits(p)
                return tuple(z[a]*(-1 if sig>>j&1 else 1)%7 for j,a in enumerate(axes))
            keep=ALL
            for p,q in conflicts:
                x,y=vec(p),vec(q)
                good=allowed(tuple((v-u)%7 for u,v in zip(x,y,strict=True)))
                for j,t in enumerate(x):
                    good=move(good,j,-t)
                keep&=good
                if not keep:break
            for t in points(keep):
                remain+=1
                def g(x):
                    return add(pack(vec(x)),t)
                require(zone(map(g,L)) & zone(map(g,D)) & c_mask, 'reflected double contact')
    return dict(common=len(J), cycle=sorted(ring), difference_classes=classes,
                large_overlaps=sorted(map(list,counts.items())), cycle_survivors=remain)


def verify():
    seed = json.loads(DATA.read_text())
    core, a, b, mate = recover(seed)
    k = bits(core)
    x = set(seed['X'])
    B = set(seed['I0'])-{p for p,q in seed['private_pairs']}
    H,V = set(seed['PH']),set(seed['PV'])
    require(len(B)==359 and len(H)==len(V)==8 and not (B&H or B&V or H&V), 'seed sizes')
    require(independent(B|H) and independent(B|V),'seed extensions')
    def turn(q):
        u,v,w,s,t = digits(q)
        return pack((u,2-w,t,v,2-s))
    require(set(core)<=set(map(turn,B)),'seed in family')
    hitH, hitV = ({y for y in x if ball(y)&bits(f)} for f in (H,V))
    require(not hitH & hitV and len(x-hitH-hitV)==322, 'sharpness')
    classes = Counter()
    maxima = set()
    seed_orbit = set()
    stabilizer = []
    possible = Counter()
    attainers = 0
    output = []
    for i,t,g in motions(core,a,b):
        u,v = tuple(map(g,a)),tuple(map(g,b))
        require(set(v)==set(b), 'images of middle vertices')
        require(all(not (ball(p)&ball(q)&k) for p,q in zip(u,v,strict=True)), 'survivor')
        y = [a[b.index(z)] for z in v]
        touched = [ball(p)&k for p in u]
        n = sum(m.bit_count() for m in touched)
        classes[n] += 1
        output.append([i,t,n])
        if set(map(g,core))==set(core) and set(map(g,x))==x:
            stabilizer.append({q:g(q) for q in range(P)})
            seed_orbit.add(signature(map(g,B),map(g,H),map(g,V)))
            seed_orbit.add(signature(map(g,B),map(g,V),map(g,H)))
        if n in (0,40):
            require(all(ball(p)>>z&1 for p,z in zip(u,y,strict=True)), 'obstruction')
            continue
        require(all(ball(p)&k==0 for p in v),'core sees a middle vertex')
        same = [{j for j in range(10) if h!=j and touched[h]&touched[j]} for h in range(10)]
        if n==50:
            for deleted in combinations(range(10),2):
                rest = set(range(10))-set(deleted)
                queue = [min(rest)]
                for r in queue:
                    queue.extend(sorted((same[r]&rest)-set(queue)))
                require(set(queue)==rest,'two-deletion connectivity')
            continue
        require(n==55 and all(len(row)==2 for row in same),'unexpected type')
        cycle = [0]
        for _ in range(9):
            cycle.append(min(same[cycle[-1]]-set(cycle)))
        require(len(set(cycle))==10 and 0 in same[cycle[-1]], 'ten-cycle')
        require(all(mate[p]==cycle[(j+5)%10] for j,p in enumerate(cycle)), 'antipodes')
        deg = [touched[p].bit_count() for p in cycle]
        require(deg==[5,6]*5 or deg==[6,5]*5,'alternation')
        require(all((touched[cycle[j]] & touched[cycle[j-1]]).bit_count()==1 for j in range(10)),
                'single overlaps')
        for erased in combinations(range(10),2):
            gap = min(erased[1]-erased[0],10+erased[0]-erased[1])
            if gap<4:
                continue
            absent = {cycle[e] for e in erased}
            active = set(range(10))-absent
            neutral = 367-8-(55-sum(deg[e] for e in erased)-6)
            possible[neutral] += 1
            if neutral!=322:
                continue
            require(all(mate[j] in active for j in absent),'forced completion')
            # Only the two colorings of the surviving arcs are possible.
            first = [min(active)]
            for j in first:
                first.extend(sorted((same[j]&active)-set(first)))
            require(sorted([len(first),8-len(first)])==[3,5], 'arc lengths')
            for left in (set(first),active-set(first)):
                h = {u[j] if j in left else v[j] for j in active}
                w = {v[j] if j in left else u[j] for j in active}
                base = set(map(g,core)) | {u[j] for j in absent}
                require(len(base)==359 and independent(base|h) and independent(base|w), 'maximizer')
                pa,pb = ({e for e in x if ball(e)&bits(r)} for r in (h,w))
                require(not pa&pb and sorted((len(pa),len(pb)))==[19,26], 'exposed sizes')
                maxima.add(signature(base,h,w))
                attainers += 1
    require(classes==Counter({0:10,40:10,50:10,55:10}), 'class distribution')
    require(possible==Counter({320:50,321:50,322:50}), 'neutral upper limits')
    require(len(maxima)==20 and len(seed_orbit)==10 and seed_orbit<maxima,
            'normalized counts')
    require(len(stabilizer)==5,'stabilizer')
    first = signature(B,H,V)
    other = [q for q in maxima if q[1:]==first[1:] and q!=first]
    require(len(other)==1,'second choice with the given transversals')
    second = other[0]
    off = set(second[0])
    orbit = {signature(map(g.__getitem__,off),map(g.__getitem__,r),map(g.__getitem__,s))
             for g in stabilizer for r,s in ((H,V),(V,H))}
    require(orbit==maxima-seed_orbit,'second orbit')
    require(len(B&off)==344,'overlap')
    require(len({q[1:] for q in maxima})==10,'ordered transversal pairs')
    require(attainers==100,'labelled maximizers')
    geo = pose_tests(core,a,b,stabilizer)
    return dict(relative=geo,core=len(core), pairs=list(map(list,zip(a,b))), mate=list(mate),
                tested=3840*P, eligible=output, normal_descriptions=attainers,
                normalized_ordered_triples=len(maxima), sharp_neutral=322,
                stabilizer_size=len(stabilizer), second_drop=sorted(B-off), second_add=sorted(off-B))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true',help='write the finite check results')
    cli = parser.parse_args()
    report = verify()
    path = HERE/'certificate.json'
    if cli.record:
        path.write_text(json.dumps(report,indent=2)+'\n')
    else:
        require(report==json.loads(path.read_text()),'record mismatch')
    print('PASS',report['tested'],'alignments,',len(report['eligible']),'survivors,',
          report['normalized_ordered_triples'],'normalized ordered maximizers')
