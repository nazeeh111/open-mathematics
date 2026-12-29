"""Compare independently slotted holes with a literal column transfer search."""
from random import Random
from collections import Counter
from test_wide_masks import literal,sweep
from separated_masks import shape,separated
from wide_masks import OutsideRange

stats = Counter()
rng = Random(2912)


def trial(H,a,b,count):
    p = a*b
    L = 2080*p
    for test in range(count):
        t = rng.randrange(2,6)
        # Positions need not have aligned elevations or equal widths.
        gaps = []
        x = 0
        for i in range(t):
            x += L+(0 if test%11==0 else rng.randrange(p))
            w = L
            h = rng.randrange(1,H-3)
            if i==0 and test%5==1:
                h = 1
                w += b
            elif i==1 and test%5==1:
                h = 1
                w += a
            elif i==t-1 and test%5==2:
                h = 1
                w += 1
            elif test%11 and test%2==0:
                w += a
                h = b
            y = rng.randrange(2,H-h-1)
            gaps.append((x,y,w,h))
            x += w
        W = x+L
        satisfy = []
        for r in range(p):
            if all(not (H%m and (W+r)%m)
                   for m in (a,b) if not any(w%m and h%m for _,_,w,h in gaps)):
                if shape(W+r,H,gaps).area%p==0:
                    satisfy.append(r)
        W += rng.choice(satisfy or list(range(p)))
        mask = shape(W,H,gaps)
        plan = separated(W,H,a,b,gaps)
        observed = literal(mask,a,b)
        assert observed==(plan is not None),(W,H,a,b,gaps,plan)
        if plan is not None:
            sweep(mask,a,b,plan)
            stats["yes"] += 1
            stats["most grids"] = max(stats["most grids"],len(plan))
        else:
            stats["no"] += 1
        stats["cases"] += 1
        positions = [set(j for j,(_,_,w,h) in enumerate(gaps) if w%m and h%m)
                     for m in (a,b)]
        if all(positions) and positions[0]!=positions[1]:
            stats["different active holes"] += 1
            stats["different both feasible"] += observed
    print("through",H,a,b,dict(stats),flush=True)


def huge():
    a,b = 2**80+1,2**80+3
    L = a*b*2**500
    H = 11*L
    holes = [(L+3*i*L,(1+i%3)*L,L,(i%5+1)*L) for i in range(20)]
    W = 61*L
    mask = shape(W,H,holes)
    grids = separated(W,H,a,b,holes)
    assert grids
    sweep(mask,a,b,grids)
    print("large",len(holes),"holes",len(grids),"grids",flush=True)


def two():
    a,b,H = 2,3,7
    L = 2080*a*b
    W = 5*L+5
    cases = yes = 0
    for i in range(6):
        for j in range(6):
            for y in (2,3,4):
                for z in (2,3,4):
                    # First test the canonical widths. If the final gap is
                    # short, add an extra whole period to the outer wall.
                    V = W+12
                    holes = ((L+i,y,L+3,1),(3*L+3+i+j,z,L+2,1))
                    M = shape(V,H,holes)
                    plan = separated(V,H,a,b,holes)
                    truth = literal(M,a,b)
                    assert (plan is not None)==truth
                    if truth:
                        sweep(M,a,b,plan)
                        yes += 1
                    cases += 1
    assert yes>0
    print("two distinct active holes",cases,"cases",yes,"yes",flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    huge()
    two()
    for case in [(9,2,3,260),(8,3,2,150),(10,2,5,120),(11,3,4,100)]:
        trial(*case)
