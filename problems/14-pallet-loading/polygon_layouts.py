"""Affine images of bounded integer polytopes for the width family.

Use Layout(K,s,d,nu) for beta=2*K+1, even=True for beta=2*K+2.
The class verifies all model hypotheses. Its terms(e) method emits
records with at most e integer parameters for e=2,3,4. With four
parameters the list has at most 53 records for odd beta and 74 for even.
Empty domains are allowed. Each parameter has a closed integer interval.
All forms in record.inequalities and record.stage must be nonnegative.
A Form stores a constant followed by coefficients in record.names order.
"""
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Form:
    coeffs: tuple[int, ...]

    def __call__(self, *point):
        if len(point)+1 != len(self.coeffs):
            raise ValueError("wrong number of parameters")
        return self.coeffs[0]+sum(a*x for a, x in zip(self.coeffs[1:], point))

    def __mul__(self, c):
        if type(c) is not int:
            return NotImplemented
        return Form(tuple(c*x for x in self.coeffs))

    __rmul__ = __mul__

    def __add__(self, f):
        if type(f) is int:
            return Form((self.coeffs[0]+f,)+self.coeffs[1:])
        if type(f) is not Form or len(f.coeffs) != len(self.coeffs):
            return NotImplemented
        return Form(tuple(x+y for x, y in zip(self.coeffs, f.coeffs)))

    __radd__ = __add__

    def __sub__(self, f):
        return self+(-1)*f

    def __rsub__(self, f):
        return self*(-1)+f


@dataclass(frozen=True)
class Record:
    """Orientation, ordered parameters, inclusive ranges, forms and anchor map."""
    orientation: str
    names: tuple[str, ...]
    bounds: tuple[tuple[int, int], ...]
    inequalities: tuple[Form, ...]
    x: Form
    y: Form
    stage: tuple[Form, ...] = ()

    def at(self, *point):
        """Return the oriented anchor or None outside the integer domain."""
        if len(point) != len(self.names) or any(type(i) is not int for i in point):
            raise ValueError("expected one integer per parameter")
        if not all(a <= i <= b for i, (a,b) in zip(point, self.bounds)):
            return None
        if not all(g(*point) >= 0 for g in self.inequalities+self.stage):
            return None
        return self.orientation, self.x(*point), self.y(*point)

    def contains(self, x, y, z=0, c=0):
        """Test an anchor given the stage indices, solving for its tile indices."""
        prefix = tuple({'z': z, 'c': c}[name] for name in self.names[:-2])
        t, tx = divmod(x-self.x(*prefix, 0, 0), self.x.coeffs[-2])
        j, jy = divmod(y-self.y(*prefix, 0, 0), self.y.coeffs[-1])
        return not tx and not jy and self.at(*prefix, t, j) is not None

    def expand(self):
        """For small examples only, enumerate integer points in the domain."""
        loops = (range(lo, hi+1) for lo, hi in self.bounds[:-2])
        left, right, rows = self.inequalities
        for prefix in product(*loops):
            if not all(g(*prefix,0,0)>=0 for g in self.stage):
                continue
            width = self.x.coeffs[-2]
            t0 = max(0, -(left(*prefix, 0, 0)//width))
            t1 = min(self.bounds[-2][1], right(*prefix, 0, 0)//width)
            j1 = min(self.bounds[-1][1], rows(*prefix, 0, 0))
            for t in range(t0, t1+1):
                for j in range(j1+1):
                    yield self.orientation, self.x(*prefix, t, j), self.y(*prefix, t, j)


@dataclass(frozen=True)
class Layout:
    K: int
    s: int
    d: int
    nu: int = 0
    even: bool = False

    def __post_init__(self):
        if any(type(i) is not int for i in (self.K,self.s,self.d,self.nu)):
            raise ValueError("use integer parameters")
        if type(self.even) is not bool:
            raise ValueError("even must be a Boolean")
        if self.beta < 2 or self.s < 1 or self.d < self.h or self.nu < 0:
            raise ValueError("expected beta >= 2, s positive, d >= h and nu >= 0")

    @property
    def beta(self):
        return 2*self.K+1+int(self.even)

    @property
    def a(self):
        return self.beta*self.s+1

    @property
    def h(self):
        return self.a-self.s

    @property
    def b(self):
        return self.d*self.a+1

    @property
    def stride(self):
        return (self.a-1)*self.b

    @property
    def W(self):
        return (self.h+1)*self.stride+(self.nu+self.extra)*self.a*self.b+1

    @property
    def extra(self):
        return self.s-1 if self.even else 0

    @property
    def H(self):
        return self.beta*self.b+(self.d+self.h)*self.a

    @property
    def count(self):
        return self.W*self.H//(self.a*self.b)

    def terms(self, dimension=4):
        """Generate all records, splitting the shorter stage range first."""
        if type(dimension) is not int or dimension not in (2,3,4):
            raise ValueError("dimension must be 2, 3 or 4")
        yield from self._block('initial', 0, 0, 0, 0, ())
        yield from self._block('terminal', 0, 0, 0, 0, ())
        if self.even:
            for side,rows,delta,start,stop in (
                ('repeat', self.K+1,0,0,self.s-1),
                ('switch', self.K+1,0,self.s-1,self.s),
                ('up',self.K,0,0,self.K*self.s),
                ('up_other',self.K+1,self.s,0,self.K*self.s),
                ('down',self.K+1,self.s,0,self.K*self.s),
                ('down_other',self.K,1,0,self.K*self.s)):
                if start>=stop:
                    continue
                first=(start+delta)//rows
                last=(stop-1+delta)//rows
                if dimension==4:
                    free=('z','c')
                elif dimension==3:
                    free=('c',) if last-first+1<=rows else ('z',)
                else:
                    free=()
                for z0 in range(first,first+1 if 'z' in free else last+1):
                    for c0 in range(1 if 'c' in free else rows):
                        if not free and not start<=z0*rows+c0-delta<stop:
                            continue
                        yield from self._block(side,z0,last,c0,rows-1,free,
                                               (rows,delta,start,stop))
            return
        if dimension == 4:
            names = ('z', 'c')
        elif dimension == 3:
            names = ('c',) if self.s <= self.K else ('z',)
        else:
            names = ()
        for side, l, r in (('top', 0, self.K-1), ('lower', 0, self.K-2),
                           ('last', self.K-1, self.K-1)):
            if l > r:
                continue
            for z0 in range(1 if 'z' in names else self.s):
                for c0 in range(l, l+1 if 'c' in names else r+1):
                    yield from self._block(side, z0, self.s-1, c0, r, names)

    def _block(self, side, z0, z1, c0, c1, free, seq=None):
        a, b, h, N = self.a, self.b, self.h, self.d+self.h
        K, s, d, H, W = self.K, self.s, self.d, self.H, self.W
        names = free+('t', 'j')
        boxes = {'z': (z0,z1), 'c': (c0,c1), 't': (0,W), 'j': (0,H)}
        bounds = tuple(boxes[name] for name in names)
        def var(name):
            return Form((0,)+tuple(int(n == name) for n in names))
        t, j = var('t'), var('j')
        top = (side=='initial' and not self.even) or side in ('top','up','up_other')
        stage=()
        def tile(o, phase, left, right, y, rows):
            width, height = (b,a) if o == 'H' else (a,b)
            x = phase+width*t
            bottom = H-y-height*(j+1) if top else y+height*j
            return Record(o, names, bounds, (x-left,right-1-x,rows-1-j), x, bottom, stage)

        if side == 'initial':
            F = self.stride
            J = K+int(self.even)
            u = J*s
            U = u*a+J*b
            yield tile('H', 0, 0, F, 0, u)
            yield tile('V', 0, 0, F+1, u*a, J+1)
            yield tile('H', 0, 0, F, U+b, d+1)
            yield tile('V', 0, 0, F+1, H-K*s*a-K*b, K)
            yield tile('H', 0, 0, F, H-K*s*a, K*s)
            return
        if side == 'terminal':
            X = h*self.stride+self.extra*a*b
            J = K+int(self.even)+1
            yield tile('V', s, X, W, 0, J)
            yield tile('H', 1, X+1, W, J*b, N)
            yield tile('V', s, X, W, J*b+N*a, K)
            return

        z = var('z') if 'z' in free else z0
        c = var('c') if 'c' in free else c0
        # Each row uses only one quotient and remainder. The unchanged
        # opposite bands use their own pair on alternating even stages.
        if seq is not None:
            rows,delta,start,stop=seq
            m=rows*z+c-delta+0*t
            stage=(m-start,stop-1-m)
            first=side in ('repeat','switch')
            i=m+1 if first else self.s+2*m+(1 if top else 2)
            v=m if top or first else self.s+m
            J=K if top else K+1
            other=self.beta-1-J
            X=i*self.stride+(m if first else self.s-1)*a*b
            F=X+self.stride+(a*b if side=='repeat' else 0)
            zz=cc=0
        else:
            first=False
            J=other=K
            v=K*z+c
            i=2*v+(1 if top else 2)
            X=i*self.stride
            F=X+self.stride
            zz=z+int(side=='last')
            cc=0 if side=='last' else c+int(side=='lower')
        u=J*s-v
        w=h-i-u
        if side in ('up_other','down_other'):
            yield tile('V', z, X, F, H-w*a-(other-c)*b, other-c)
            yield tile('V', z+1, X, F, H-w*a-other*b, c)
            return
        if seq is None or first:
            yield tile('V', zz, X, F, H-w*a-(other-cc)*b, other-cc)
            yield tile('V', zz+1, X, F, H-w*a-other*b, cc)

        Y=X+(i+z)*b
        Z=Y+b
        U=u*a+J*b
        p=J-c
        L=(u-1)*a+(p-1)*b
        r=1 if first else i
        T=X+self.stride+1 if side=='repeat' else F+1
        G=X+a*b if side=='repeat' else F

        yield tile('H', 0, X, F, 0, u-1)
        yield tile('H', 0, X, Y, (u-1)*a, 1)
        yield tile('H', 0, X, F, H-w*a, w)
        yield tile('H', 1, X+1, Y+1, U, d)
        yield tile('H', 1, X+1, T, U+d*a, r)
        if first:
            yield tile('H', 1, X+1, T, U+(d+r)*a+b, i-1)
        yield tile('H', 0, Y, Z, L, d+1)
        yield tile('H', 0, Z, G, U-a, d+1)
        yield tile('V', z, X, Y, u*a, p)
        yield tile('V', z+1, X, Y+1, u*a+p*b, c)
        yield tile('V', z, Y, F, (u-1)*a, p-1)
        yield tile('V', z+1, Y+1, Z, L+(d+1)*a, c+1)
        yield tile('V', z+1, Z, F, L, c+1)
        yield tile('V', a-i, X, T, U+(d+r)*a, 1)
        if side=='repeat':
            yield tile('V', a-i, T, G, U+d*a, 1)
            yield tile('V', a-i, G, F+1, U-a, 1)
            yield tile('H', 1, T, F+1, U+d*a+b, i)
            yield tile('H', 0, G, F, U-a+b, d+1)

    def anchor(self, x, y):
        """Return H or V at an exact anchor, or None, in polynomial bit time."""
        if type(x) is not int or type(y) is not int:
            raise ValueError("expected integer coordinates")
        if x < 0 or x >= self.W or y < 0 or y >= self.H:
            return None
        if self.even and self.stride<=x<(self.s+1)*self.stride+self.extra*self.a*self.b:
            u=(x-self.stride)//(self.stride+self.a*self.b)
            pairs=[divmod(u,self.K+1)]
        else:
            i=(x-self.extra*self.a*self.b)//self.stride
            if self.even and self.K:
                u,lower=divmod(i-self.s-1,2)
                pairs=[divmod(u+self.s,self.K+1),divmod(u+lower,self.K)]
            elif self.even:
                pairs=[(0,0)]
            else:
                pairs=[divmod((i-1)//2,self.K)]
        for rec in self.terms():
            if any(rec.contains(x,y,z,c) for z,c in pairs):
                return rec.orientation
        return None
