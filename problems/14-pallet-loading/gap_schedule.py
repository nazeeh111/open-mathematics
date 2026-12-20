"""Direct access to the grids promised by the interval selection theorem."""
from arc_schedule import Schedule, _Frame, _Supply, _one, _push, _runs, _walk
from cyclic import verify_grids
from distant import _compact
from gap_return import gap_plan, verify_gap
from mixed_strip import SearchLimit


def _blocks(p):
    t, w, s = p.board, p.move, p.steps
    W, b, a, D = t.W, t.b, t.a, t.D
    m = t.S-p.beta
    R, K = (s.height*b+s.cost)//a, (s.k*b-s.L)//a
    if R+s.q*K != p.alpha:
        raise ArithmeticError("row decomposition")
    bands = ((p.beta, 0),)
    out = []

    def gap(pre, rows, phase, post, width, height):
        if width < 0 or width % a or rows*a < height*b:
            raise ArithmeticError("invalid filled gap")
        out.append(_one(_Frame(bands, pre, (rows, phase), post, width, fill=height)))

    def shift(groups, phases):
        # Each group is (number of bands, rows in a copy, copies, shift).
        nonlocal bands
        sizes = [n*q for _, n, q, _ in groups]
        if sum(sizes) != p.alpha:
            raise ArithmeticError("inconsistent stack")
        for h in sorted(range(len(groups)), key=lambda i: -groups[i][0]):
            k, n, q, delta = groups[h]
            if not q or not delta:
                continue
            if (not 1 <= k <= p.beta or n <= 0 or
                    delta*(n*a-k*b) < 0 or abs(delta) > b):
                raise ArithmeticError("incompatible exchange")

            def at(i, j=h, rows=n, old=tuple(zip(sizes, phases)), y=bands, v=k, d=delta):
                total, start = old[j]
                lo = _runs(*old[:j], (i*rows, start+d))
                hi = _runs((total-(i+1)*rows, start), *old[j+1:])
                return _Frame(_push(y, v, i*d), lo, (rows, start), hi, d, v)

            out.append((q, at))
            bands = _push(bands, k, q*delta)
            phases[h] += delta

    def walk(rows, j, phase, step, post=()):
        nonlocal bands
        if step:
            block, bands = _walk(bands, W, a, b, rows, j, phase, step,
                                 post, not p.correction)
            out.append(block)

    if w.kind == "extra":
        walk(p.alpha, m, 0, -D)
    elif w.kind == "opposite":
        walk(p.alpha, m, 0, b-D)
    elif w.kind == "mixed":
        shift(((s.k, K, s.q+s.copies, -D), (s.r, R//s.layers-s.c*K, s.layers, b-D)), [0, 0])
    elif w.kind == "single":
        T = w.index*b-D
        if not p.correction and T % a == 0 and p.beta % s.k == 0:
            # Treat each packet of k bands as a single moving stack.
            z = ((p.beta//s.k, 0),)
            supply = _Supply(z, W, a, 0, s.q*D)

            def at(i):
                return _Frame(z, _runs((R, 0), (i*K, -D)), (K, 0),
                              _runs(((s.q-1-i)*K, 0)), -D,
                              supply=supply, minus=i*D, stack=s.k)

            out.append((s.q, at))
            bands = ((p.beta, W),)
        else:
            shift(((0, R, 1, 0), (s.k, K, s.q, -D)), [0, 0])
        width = (T+a//2)//a*a
        post = ((s.q*K, -D),)
        gap((), R, 0, post, width, s.height)
        walk(R, s.height, width, T-width, post)
    elif w.kind == "pair":
        d = s.shared
        x, y = (D-w.index*b) % a, (D-w.copies*b) % a
        P, Q = w.index*b-D+x, w.copies*b-D+y
        if x+y > D:
            raise ArithmeticError("pair fails the cover inequality")
        gap((), R, 0, ((s.q*K, 0),), P, s.height)
        shift(((s.k, K, s.copies, -x), (s.r, R//s.layers-s.c*K, s.layers, D-x-y),
               (s.k, K, d, -y), (s.k, K, s.q-d, -D)), [P, P, 0, 0])
        gap(((s.copies*K, -D),), R-(s.copies-d)*K, -y, _runs(((s.q-d)*K, -D)),
            Q, s.height-(s.copies-d)*s.k)
    else:
        raise ArithmeticError("unknown gap term")
    if p.correction:
        if not 0 < p.correction <= a:
            raise ArithmeticError("invalid phase correction")
        final, _ = _walk(bands, W, a, b, p.alpha, 0, W, p.correction, closed=True)
        out.append(final)
    return out


class GapSchedule(Schedule):
    """Same indexing convention as Schedule, using only a bounded list of blocks."""
    def __init__(self, A, B, u, v, *, plan=None):
        p = gap_plan(A, B, u, v) if plan is None else plan
        if p is None or not verify_gap(A, B, u, v, 1, p):
            raise ValueError("no certified schedule")
        self.record = p
        self.plan = p.board
        self.flip = _compact(A, B, u, v)[4]
        self.width = p.board.W
        self.count = p.lower
        self.frame = (32*p.beta+40)*p.board.a*p.board.b
        self.blocks, self.extra = _blocks(p), []
        self.moves = sum(n for n, _ in self.blocks)
        if (1+self.moves)*self.frame > self.width:
            raise ArithmeticError("insufficient frame reserve")


def gap_grids(A, B, u, v, *, max_slots=20000, plan=None):
    """Optional expansion with an explicit cap, followed by full grid checks."""
    if max_slots is not None and (type(max_slots) is not int or max_slots < 0):
        raise ValueError("nonnegative slot limit or None required")
    s = GapSchedule(A, B, u, v, plan=plan)
    out = []
    for i in range(s.moves+1):
        for j in range(s.parts(i)):
            n = s.runs(i, j)
            if max_slots is not None:
                if n > max_slots:
                    raise SearchLimit("too many slots to materialize")
                max_slots -= n
            for k in range(n):
                box = s.grid_at(i, j, k)
                if box is not None:
                    out.append(box)
    if (sum(g.columns*g.rows for g in out) != s.count or
            not verify_grids(A, B, u, v, s.count, out)):
        raise ArithmeticError("geometry or count failed on the original input")
    return tuple(out)
