"""Check comparable opening spans without expanding large middle stacks."""

from collections import Counter
from itertools import product
from random import Random

from comparable_rows import Span, comparable_spans, comparable_rows
from criterion import Checks


def need(t, *info):
    if not t:
        raise ArithmeticError(info)


def trace(a, b, stack, cut):
    """Record all nonrenewing groups in their physical order."""
    y, live = 0, []
    for token, copies in stack:
        if token is None:
            y += a*b
            continue
        w, h, phase = (b, a, token) if token >= 0 else (a, b, ~token)
        need(0 <= phase < w and copies > 0)
        if (cut - phase) % w:
            if live and live[-1][0] == token and live[-1][2] == y:
                live[-1][2] += h * copies
            else:
                live.append([token, y, y + h * copies])
        y += h * copies
    return y, live


def physical(a, b, D, left, right, start, end, spans):
    def exterior(word, rank):
        n = sum(rank)
        return [(c, 1) for c in word[:n] + (None,) + word[n:]]

    previous = exterior(left, start)
    t = 0
    for z in spans:
        need(isinstance(z, Span) and z.lo == t < z.hi <= D)
        now = [(c, 1) for c in z.bottom] + [(z.label, z.copies)]
        now.extend((c, 1) for c in z.top)
        need(trace(a,b,previous,t) == trace(a,b,now,t), t, previous, now)
        previous, t = now, z.hi
    need(t == D and trace(a,b,previous,D) == trace(a,b,exterior(right,end),D))


def predecessors(order):
    j, ranks = 0, []
    for c in order:
        if c < 0:
            j += 1
        else:
            ranks.append(j)
    return tuple(ranks)


def shuffles(a, b):
    if not a or not b:
        yield a + b
        return
    for suffix in shuffles(a[1:], b):
        yield a[:1] + suffix
    for suffix in shuffles(a, b[1:]):
        yield b[:1] + suffix


def orders(u, v, rank):
    i, j = rank
    for low in shuffles(u[:i], v[:j]):
        for high in shuffles(u[i:], v[j:]):
            yield low + high


def cases(a, b, u, v, D, x, y, counts):
    checks = Checks(a, b, u, tuple(~c for c in v), x, y, D)
    for l, r in product(orders(u,v,x), orders(u,v,y)):
        args = a,b,D,l,r,x,y
        value = comparable_spans(*args)
        expected = checks.test(predecessors(l), predecessors(r))
        need((value is not None) == expected, args, value, expected)
        counts["feasible" if expected else "infeasible"] += 1
        if value is not None:
            physical(*args,value)
            counts["spans"] += len(value)


def all_small():
    a,b = 2,3
    counts = Counter()
    for m,n in product(range(b),range(a)):
        for u,v in product(product(range(b),repeat=m),product((-1,-2),repeat=n)):
            ports = list(product(range(m+1),range(n+1)))
            for x,y in product(ports,repeat=2):
                if (x[0]-y[0])*(x[1]-y[1]) < 0:
                    continue
                for D in range(1,3*a*b+1):
                    cases(a,b,u,v,D,x,y,counts)
    print("All comparable 2 by 3 ports through three periods",dict(counts),flush=True)


def larger():
    rng=Random(55)
    counts=Counter()
    for a,b in ((3,4),(3,5),(4,5),(5,7)):
        for _ in range(160):
            m,n=rng.randrange(1,b),rng.randrange(1,a)
            u=tuple(rng.randrange(b) for _ in range(m))
            v=tuple(~rng.randrange(a) for _ in range(n))
            aa=sorted(rng.randrange(m+1) for _ in range(2))
            bb=sorted(rng.randrange(n+1) for _ in range(2))
            x,y=zip(aa,bb)
            if rng.randrange(2):
                x,y=y,x
            cases(a,b,u,v,rng.randint(1,5*a*b),x,y,counts)
    print("Longer lists",dict(counts),flush=True)


def huge():
    a=1<<4096
    b=a+1
    D=7*a*b
    u,v=(0,1,0),(~0,~2)
    counts=Counter()
    cases(a,b,u,v,D,(0,0),(3,2),counts)
    need(counts["feasible"]>0)
    print("Binary width",D.bit_length(),"bits",dict(counts),flush=True)


if __name__ == "__main__":
    huge()
    all_small()
    larger()
