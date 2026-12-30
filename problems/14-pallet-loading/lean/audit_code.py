"""Independent arithmetic checks for SupportCodeReplay.lean.

For each ordinary case, enumerate fitting wall pairs and feasible counts
directly. Two large square boards instead use their exact grid capacity.
The only input to the Lean reader, beyond the five problem integers, is
the packed natural number.
"""
import json
from itertools import product
from random import Random


def wall(W, a, b, x, y):
    return max(i*x+j*y for i in range(W//a+1) for j in range((W-i*a)//b+1))


def admitted(W, H, a, b, n, probe):
    u, v, r, s, m = probe
    X, Y = wall(W, a, b, u, v), wall(H, a, b, r, s)
    lift_x, lift_y = X % m, Y % m
    waste = min(lift_x*lift_y, (m-lift_x)*(m-lift_y))
    return {k for k in range(n+1) if k*v*r+(n-k)*u*s+waste <= X*Y}


def probe(m, z, w, tag):
    return (z, m, w, m, m) if tag else (m, z, m, w, m)


def emit(*data):
    print(json.dumps(data, separators=(",", ":")))


def compare(W, H, a, b, n, first, second, *, overflow=False, answer=None):
    N = W*H + int(max(a,b) > min(W,H))

    def number(digits):
        m, z, w, tag = digits
        assert 1 <= min(m,z,w) <= max(m,z,w) <= N
        return sum(k*N**i for i, k in enumerate((m-1,z-1,w-1,tag)))

    c = number(first) + 2*N**3*number(second)
    assert 0 <= c < 4*N**6
    if overflow:
        emit(W, H, a, b, n, c+4*N**6, 0)
        return
    p, q = probe(*first), probe(*second)
    if answer is None:
        answer = admitted(W,H,a,b,n,p).isdisjoint(admitted(W,H,a,b,n,q))
    emit(W, H, a, b, n, c, int(answer), *p, *q)


def main():
    one = (1,1,1,0)
    for a, b in ((1,2), (2,1), (2,2)):
        probes = tuple(product(range(1,3), range(1,3), range(1,3), range(2)))
        for p, q in product(probes, repeat=2):
            compare(1,1,a,b,1,p,q)
        compare(1,1,a,b,1,one,one,overflow=True)

    boards = [
        (164,135,7,23,136,(130,40,39,1),(6,21,20,0)),
        (39,15,4,5,27,one,one),
        (14,13,3,4,14,(4,5,6,0),(4,7,6,0)),
        (24,22,3,5,34,(20,12,11,1),(6,3,4,1)),
        (1189,841,37,26,1038,(19,27,27,1),(19,27,27,1)),
    ]
    for W,H,a,b,n,p,q in boards:
        for factor in (1,2**256,2**1024):
            for target in (n,n+1):
                compare(W*factor,H*factor,a*factor,b*factor,target,p,q)
                compare(W*factor,H*factor,a*factor,b*factor,target,q,p)
    rng = Random(550129)
    for index in range(2048):
        W,H = rng.randrange(1,33),rng.randrange(1,33)
        a,b = rng.randrange(1,13),rng.randrange(1,13)
        N = W*H + int(max(a,b)>min(W,H))
        n = max(1,W*H//(a*b)+rng.randrange(-2,4))

        def digits():
            return (*(rng.randrange(1,N+1) for _ in range(3)),rng.randrange(2))

        p,q = digits(),digits()
        if index%5 == 0:
            p = (N,N,N,1)
        if index%7 == 0:
            q = (N,N,N,1)
        compare(W,H,a,b,n,p,q,overflow=index%23==0)
    for power in (256,1024):
        W = H = 2**power
        for excess in (0,1):
            compare(W,H,1,1,W*H+excess,one,one,answer=excess)


if __name__ == "__main__":
    main()
