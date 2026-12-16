"""Reconstruct every packed word used by the Lean order-88 checker."""
from pathlib import Path
import re
from adjacent import REPS, layout, vectors, at_shift


def pack(values, base):
    assert all(0 <= x < base for x in values)
    return sum(x * base**j for j,x in enumerate(values))


def profile(b,i):
    shift = b//2 if b%2 == 0 else 89-(b+1)//2
    t = (pow(3,i,89)+shift) % 89
    raw = min(2*t, 177-2*t)
    assert raw != b
    return raw-int(raw>b)


def part(a,b,u):
    if a==b:
        return 0
    if u==b:
        return abs(a-b)
    return 2*abs(u-b)-abs(a-b)


def data(b, codes, stored):
    X = [profile(b,i) for i in range(88)]
    order = layout(b)
    assert all(X[i]==order.index(pow(3,i,89)) for i in range(88))
    r = min(b,88-b)
    K,w = codes.get(r, (1, [0]*43 + [2 if r<=17 else -1]))
    U,V = at_shift(r,K,w)

    def weight(d):
        if d==0:
            return 0
        z = pow(3,d,89)
        return (1+(d==44))*w[REPS.index(min(z,pow(z,-1,89)))]

    Z = [weight(d) for d in range(88)]
    assert all(Z[-d]==z and -2*K<=z<=4*K for d,z in enumerate(Z))
    nz = [d for d,z in enumerate(Z) if z]
    target = sum(z*2610+2*min(z,0) for z in Z)

    def row(a,u):
        i = X.index(a)
        return sum(Z[d]*part(a,X[(i+d)%88],u) for d in nz)

    base = [row(a,a) for a in range(88)]
    if b<=44:
        # Consecutive prices give tight inequalities for the forward moves.
        # The two endpoint charges cover every adjacent transposition.
        charges, p = [0], [0]
        for a in range(87):
            up = row(a,a+1)-base[a]
            pair = up+row(a+1,a)-base[a+1]
            p.append(p[-1]+up-charges[-1])
            charges.append(max(0,pair-charges[-1]))
        assert sum(charges)==4*V
        p = [x-min(p) for x in p]
        stored[b] = p
    else:
        p = list(reversed(stored[r]))
    cap = sum(max(row(a,u)+p[a]-p[u] for u in (a,a+1,a-1) if 0<=u<88)
              for a in range(88))
    assert target-sum(base)==4*U
    assert target-cap==4*(U-V) and 11*(target-cap)>170*K
    if b in (18,19,69,70):
        print("Missing rank",b,"target",target,"cap",cap,"margin",target-cap)
    return Z


def verify():
    log = [0]+[next(i for i in range(88) if pow(3,i,89)==k) for k in range(1,89)]
    words = [pack(log,128)]
    prices = {}
    codes = vectors()
    for b in range(89):
        z = data(b,codes,prices)
        if b in (18,19):
            words.append(pack([q+2048 for q in z],8192))
    for b,p in prices.items():
        words.append(pack(p,1048576 if b in (18,19) else 1024))
    root = Path(__file__).resolve().parents[1]
    src = (root/"lean"/"Order88Data.lean").read_text()
    machine = [int(x,16) for x in re.findall(r"0x[0-9a-f]+",src)]
    assert len(words)==48 and words==machine
    print("All 48 packed words and 89 dual estimates matched.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    verify()
