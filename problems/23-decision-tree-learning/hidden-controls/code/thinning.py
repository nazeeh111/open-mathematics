"""Construct a proper tree when short certificates occur often on every face.

This is the direct membership algorithm, with deliberately conservative
constants. Words are integer masks. No certificate list is supplied.
"""
from collections import Counter
from fractions import Fraction as Q
from random import SystemRandom

from learner import ceilq, check, describe, glue, log_up, positions, run_frames


def parameters(n, leaves, epsilon, u, alpha):
    check(n>0 and leaves>=1 and 0<epsilon<1 and u>=1 and 0<alpha<=1, "parameters")
    epsilon = Q(1, 1<<log_up(1/Q(epsilon)))
    alpha = Q(1, 1<<log_up(1/Q(alpha)))
    u = min(n,u)
    h = max(log_up(64*u/alpha), (log_up(4*leaves)+u-1)//u)
    r = 16*log_up(16*u)
    group = 4*u*u*r
    length = 2*(32*u*(u+1)+group)/alpha
    depth = (ceilq(2*length)+group)*log_up(4/epsilon)
    return dict(bits=h, u=u, r=r, samples=2*u*r,
                attempts=ceilq(16*u*r/alpha), depth=min(depth,n))


def witness(fixed, ones, x, cfg, ask, coins, stats):
    """First thinning preserving the label, followed by greedy minimization."""
    b = ask(x)
    free = stats["all"] ^ fixed
    candidates = free & (x if b else ~x)
    h = cfg["bits"]
    def point(support):
        return ones | (support if b else free^support)

    for _ in range(1 << (h*cfg["u"])):
        keep = candidates
        for _ in range(h):
            keep &= coins.getrandbits(stats["n"])
            if not keep:
                break
        stats["thinnings"] += 1
        if ask(point(keep)) != b:
            continue
        for i in positions(keep):
            if ask(point(keep^i)) == b:
                keep ^= i
        if keep.bit_count() <= 2*cfg["u"]:
            stats["positive" if b else "negative"] += 1
            return b,keep
        stats["long"] += 1
        return None
    return None


def learn(n, leaves, epsilon, u, alpha, oracle, *, coins=None):
    cfg = parameters(n,leaves,epsilon,u,alpha)
    if coins is None:
        coins = SystemRandom()
    stats = Counter(n=n,all=(1<<n)-1)
    table = {}
    def ask(x):
        stats["lookups"] += 1
        if x not in table:
            y = oracle(x)
            check(y in (0,1), "nonbinary label")
            table[x] = bool(y)
        return table[x]

    def node(fixed,ones,d):
        free = stats["all"] ^ fixed
        sign = ask(ones)
        if sign == ask(ones|free):
            return sign
        if d<=0:
            stats["abandoned"] += 1
            return False
        pile = []
        for _ in range(cfg["attempts"]):
            x = ones | (coins.getrandbits(n)&free)
            stats["trials"] += 1
            item = witness(fixed,ones,x,cfg,ask,coins,stats)
            if item is not None:
                pile.append(item)
                if len(pile)==cfg["samples"]:
                    break
        if len(pile)<cfg["samples"]:
            mask = free&-free
            stats["fallback"] += 1
        else:
            freq = Counter(i for _,s in pile for i in positions(s))
            bit = max(freq, key=lambda j:(freq[j],-j))
            if freq[bit]>=cfg["r"]:
                mask=bit
                stats["single"] += 1
            else:
                # Take ur certificates of whichever sign occurs more often.
                label = sum(y for y,s in pile)*2 >= len(pile)
                left = cfg["samples"]//2
                mask=0
                for y,s in pile:
                    if y==label:
                        mask |= s
                        left -= 1
                        if not left:
                            break
                check(left==0 and mask, "incomplete group")
                stats["group"]+=1
        # If the group would cross the cutoff, only build the needed prefix.
        order = list(positions(mask))[:d]
        check(order, "empty test")
        mask = sum(order)
        next_fixed = fixed|mask
        cells = {}
        assignment = mask
        while True:
            cells[assignment] = yield node(next_fixed,ones|assignment,d-len(order))
            if not assignment:
                break
            assignment = (assignment-1)&mask
        return glue(order,cells)

    result = run_frames(node(0,0,cfg["depth"]))
    stats["queries"] = len(table)
    del stats["all"]
    return result,dict(**stats,**describe(result),retention="1/"+str(1<<cfg["bits"]))
