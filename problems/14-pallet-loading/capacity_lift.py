"""Transfer long-side-multiple decisions to equal line capacities.

Both axes of the auxiliary problem use p and D=d*p+1. Each tile
query in the old coordinates leads to two independent integer maxima.
"""
from dataclasses import dataclass

from cyclic import Grid, normalized
from multiples import bounds as periods


def matches(count, rest, a, rem, p):
    """Check floor((i*rem+rest)/a) == floor(i/p) for 0 <= i <= count."""
    if count < p:
        return rest+count*rem < a
    k, h = divmod(count, p)
    step = p*rem-a
    return (rest+min(0, k*step) >= 0
            and rest+max(0, (k-1)*step)+(p-1)*rem < a
            and rest+k*step+h*rem < a)


def point(x, p, a, d, rem):
    """Largest new length of a combination under the old coordinate x."""
    limit = x//(d*p+1)
    best = limit*rem+(x-limit)//p*a
    first = x % p
    if first <= limit:
        j = first
        if p*rem > a:
            j += (limit-first)//p*p
        best = max(best, j*rem+(x-j)//p*a)
    return best


@dataclass(frozen=True)
class Profile:
    a: int
    b: int
    p: int
    Q: int
    R: int

    def model(self):
        D = self.b//self.a*self.p+1
        return periods(self.Q*D, self.R*D, self.p, D)

    @property
    def count(self):
        return self.model()[1].count

    def tile_at(self, index):
        g = self.model()[1].tile_at(index)
        d, rem = divmod(self.b, self.a)
        x = point(g.x, self.p, self.a, d, rem)
        y = point(g.y, self.p, self.a, d, rem)
        w, h = (self.a, self.b) if g.w == self.p else (self.b, self.a)
        return Grid(x, y, w, h, 1, 1)


def bounds(W, H, a, b):
    W, H, a, b, _ = normalized(W, H, a, b, 1)
    a, b = sorted((a, b))
    rem = b % a
    Q, x = divmod(W, b)
    R, y = divmod(H, b)
    if not rem or max(x, y) >= a or (rem == 1 and x == y == 0):
        return None, None
    p = (a-x+rem-1)//rem
    if not 2 <= p <= min(Q,R):
        return None, None
    if not (matches(Q, x, a, rem, p) and matches(R, y, a, rem, p)):
        return None, None
    record = Profile(a, b, p, Q, R)
    return record.model()[0], record


def verify(W, H, a, b, n, record):
    normalized(W,H,a,b,n)
    if type(record) is not Profile:
        return False
    fields = vars(record)
    if fields.keys() != Profile.__annotations__.keys() or any(type(v) is not int for v in fields.values()):
        return False
    return record == bounds(W,H,a,b)[1] and n <= record.count
