"""Replay against the original placement constraints and the frontiers.

The explicit bounding-box and tile checks do not call the arithmetic
overlap test. Cross-check both algorithms on perturbed certificates.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

import stair_records as paper


def expanded(I, records):
    """Inspect every grid in the original dimensions, without the compressed test."""
    grids = []
    for record in records:
        turn, n, rows, x, dx, y, v, dv = record
        w, h = (I.a, I.b) if turn else (I.b, I.a)
        if min(n, rows) <= 0 or n > 1 and rows*h > I.b:
            return None
        for i in range(n):
            grids.append((x+dx*i, y+I.b*i, w, h, v+dv*i, rows))
    return grids


def geometric(I, grids, unit_cells=False):
    """Return whether the individual grids give a true, interior-disjoint layout."""
    if not grids:
        return False
    boxes = []
    totals = [0, 0]
    cells = set()
    for x, y, w, h, c, r in grids:
        if min(x, y) < 0 or min(c, r) < 1:
            return False
        if (w, h) not in ((I.a, I.b), (I.b, I.a)):
            return False
        X, Y = x+w*c, y+h*r
        if X > I.W or Y > I.H:
            return False
        boxes.append((x, y, X, Y))
        totals[w == I.a] += c*r
        if unit_cells:
            for i in range(c):
                for j in range(r):
                    u, v = x+i*w, y+j*h
                    for dx in range(w):
                        for dy in range(h):
                            cell = (u+dx, v+dy)
                            if not 0 <= cell[0] < I.W or not 0 <= cell[1] < I.H or cell in cells:
                                return False
                            cells.add(cell)
    if totals != [I.k, I.ell]:
        return False
    if unit_cells and len(cells) != (I.k+I.ell)*I.a*I.b:
        return False
    return all(X <= u or U <= x or Y <= v or V <= y
               for (x, y, X, Y), (u, v, U, V) in combinations(boxes, 2))


def lift(d, a, b, value, on_width):
    x, y = (d, d-1) if on_width else (d+1, d)
    return max(i*x+(value-i*b)//a*y for i in range(value//b+1))


def normalized(I, d, grids):
    result = []
    for x, y, w, _, c, r in grids:
        box = (d, d) if w == I.b else (d-1, d+1)
        result.append((lift(d, I.a, I.b, x, True),
                       lift(d, I.a, I.b, y, False), *box, c, r))
    return result


def verify_rows(I, d, g, q, e, grids):
    """Check the row identities independently on the constructed witness."""
    horizontal, vertical = [0]*(d*(d+2)), [0]*(d*(d+2))
    rows = normalized(I, d, grids)
    for x, y, w, h, c, r in rows:
        assert x+w*c <= d*(d-1)*g and y+h*r <= d*(d+2)
        table = horizontal if h == d else vertical
        for i in range(y, y+h*r):
            table[i] += c
    c = (d-1)*(g-q)-e
    for i, (h, v) in enumerate(zip(horizontal, vertical)):
        gap = d*(d-1)*g-d*h-(d-1)*v
        if i % (d+1) == d:
            assert (h, v, gap) == (c, d*q+e, e)
        else:
            assert gap == 0 and h > c and v < d*q+e
    return list(zip(horizontal, vertical))


def verify_record(I, params, records, stats, small):
    digest = paper.encode(records)
    assert paper.decode(len(records), digest) == records
    N = sum(max(1, value.bit_length()) for value in I)
    assert len(digest) <= len(records)*(8*N+15)
    assert paper.check(I, records)
    assert not paper.check(I._replace(k=I.k+1), records)
    assert not paper.check(I._replace(ell=I.ell-1), records)
    for broken in (digest[:-1], digest+'0', 'x'+digest):
        try:
            paper.decode(len(records), broken)
        except ValueError:
            stats['malformed bit strings rejected'] += 1
        else:
            raise AssertionError('bad serialization accepted')
    d, g, q, e = params
    assert I.W == d*g*((d-1)*g+1) and I.H == d*(d*g+1)+(d-1)*g+1
    assert I.k == (d+2)*(d-1)*g-(d*d-1)*q-d*e and I.ell == d*d*q+d*e
    assert paper.optimal_count(d, g) == I.k+I.ell+g-q
    for removed in (g-q, 0):
        alt, layout = paper.two_grids(d, g, removed)
        assert len(layout) == 2 and paper.check(alt, layout)
        assert alt.ell == d*d*g and alt.k == (d-1)*g-removed
        assert alt.k+alt.ell == I.k+I.ell+g-q-removed and alt.ell != I.ell
        if small:
            assert geometric(alt, expanded(alt, layout))
        stats['two-grid alternative splits'] += 1
    assert paper.cut_limit(d, g, I.ell) == I.k-min(d-1-e, e)
    assert len(records) == 4+int((q-e) % (d+1) != 0)
    assert sum(rec.count for rec in records) == 3*d+2
    if not small:
        stats['unexpanded exponential cases'] += 1
        return
    boxes = expanded(I, records)
    assert geometric(I, boxes)
    assert boxes == [paper.grid(I, rec, i) for rec in records for i in range(rec.count)]
    verify_rows(I, *params, boxes)
    stats[f'{len(records)} records'] += 1
    if len(records) == 4 and e < q:
        stats['four after rearrangement'] += 1
    if d <= 6 and g <= 8:
        for i, record in enumerate(records):
            for field in record._fields:
                for delta in ((1,) if field == 'vertical' else (-1, 1)):
                    value = not record.vertical if field == 'vertical' else getattr(record, field)+delta
                    changed = record._replace(**{field: value})
                    trial = records[:i]+(changed,)+records[i+1:]
                    result = paper.check(I, trial)
                    assert geometric(I, expanded(I, trial)) == result
                    stats['accepted perturbations' if result else 'rejected perturbations'] += 1


def figures():
    """Read literal TikZ grid data and compare with the reproduced witnesses."""
    source = Path(__file__).with_name('stair-records.tex').read_text()
    panels = source.split(r'\begin{tikzpicture}')[1:]
    assert len(panels) == 3
    pattern = r'\\Grid'+6*r'\{(\d+)\}'
    literal = [[tuple(map(int, match)) for match in re.findall(pattern, p.split(r'\end{tikzpicture}')[0])]
               for p in panels]
    expected = []
    for params in paper.EXAMPLES:
        I = paper.sharp(*params)
        blocks = expanded(I, paper.shortest(*params))
        assert geometric(I, blocks, unit_cells=True)
        expected.append(blocks)
        d, g, q, _ = params
        for removed in (g-q, 0):
            J, plain = paper.two_grids(d, g, removed)
            assert geometric(J, expanded(J, plain), unit_cells=True)
    assert literal[0] == expected[0]+expected[1]
    args = paper.EXAMPLES[2]
    example = paper.sharp(*args)
    assert literal[1] == normalized(example, 3, expected[2])
    assert verify_rows(example, *args, expected[2]) == ([(4,12)]*3+[(1,16)])*3+[(4,12)]*3
    split = len(expected[3])
    assert literal[2][:split] == expected[3]
    full = paper.sharp(*paper.EXAMPLES[3])._replace(k=24)
    assert geometric(full, literal[2][split:], unit_cells=True)
    print('Raw figures agree with grids. All five example packings and the slicing comparison pass unit-cell checks.')


def field_scope():
    I = paper.sharp(3, 2, 1, 1)
    records = paper.shortest(3, 2, 1, 1)
    larger = records[:-1]+(records[-1]._replace(dx=2**220, dc=2**220),)
    assert paper.check(I, larger) and expanded(I, larger) == expanded(I, records)
    N = sum(x.bit_length() for x in I)
    assert len(paper.encode(records)) <= 4*(8*N+15) < len(paper.encode(larger))
    extra = records[:-1]+(records[-1]._replace(rows=2), records[-1]._replace(rows=3, y=10))
    assert paper.check(I, extra) and sum(R.count for R in extra) == 12
    print('Same four records with unused slopes. Bits',
          len(paper.encode(records)), 'and', len(paper.encode(larger)),
          'against existential budget', 4*(8*N+15))
    print('Same packing in five records and twelve grids also accepted.')


def exact_inputs():
    # The counts and the collision check must see the same records.
    class Shared(tuple):
        def __iter__(self):
            if not hasattr(self, 'items'):
                self.items = super().__iter__()
            return self.items

    class MoreRoom(paper.Instance):
        W = 4

    class Moved(paper.Record):
        x = 2

    I = paper.Instance(2, 1, 1, 2, 2, 0)
    R = paper.Record(False, 1, 1, 0, 0, 0, 1, 0)
    assert not paper.check(I, (R, R))
    assert not paper.check(I, Shared((R, R)))
    assert not paper.check(MoreRoom(*I), (R._replace(cols=2),))
    J = I._replace(W=4)
    assert not paper.check(J, (R, Moved(*R)))
    # A raw tuple constructor can bypass NamedTuple's usual arity checks.
    for fields in ((), (*J, 1)):
        assert not paper.check(tuple.__new__(paper.Instance, fields), (R, R._replace(x=2)))
    for fields in ((), (*R, 1)):
        assert not paper.check(J, (tuple.__new__(paper.Record, fields), R._replace(x=2)))
    assert paper.check(J, [R, R._replace(x=2)])
    assert paper.check(J, (R, R._replace(x=2)))


def collision_regressions():
    """Include strict boundary contact, negative offsets and internal collisions."""
    # Both endpoint grids have ample clearance. The middle grids coincide.
    R = paper.Record(False, 3, 1, 0, 5, 0, 1, 0)
    S = paper.Record(False, 3, 1, 10, -5, 0, 1, 0)
    I = paper.Instance(20, 20, 3, 5, 6, 0)
    assert not paper.check(I, (R, S))
    assert not geometric(I, expanded(I, (R, S)))
    # Touching on vertical edges and near a height-boundary offset.
    T = R._replace(x=5)
    assert paper.check(I, (R, T))
    # Probe both orders for nonintegral quotients and exact multiples.
    comparisons = 0
    for delta in range(-11, 12):
        left = R._replace(y=12)
        for phase in (0, 1, 4, 5, 7, 8, 10):
            right = T._replace(x=phase, y=12+delta)
            J = I._replace(W=30, H=40)
            expected = geometric(J, expanded(J, (left, right)))
            assert paper.check(J, (left, right)) == expected
            assert paper.check(J, (right, left)) == expected
            comparisons += 2
    # Empty lists, malformed fields and unused slopes.
    assert paper.check(I._replace(k=0), ())
    bad = [R._replace(count=0), R._replace(count=True), R._replace(rows=0),
           R._replace(y=-1), R._replace(dx=1.0), R._replace(vertical=1)]
    assert all(not paper.check(I, (record, T)) for record in bad)
    print('Both signs of record offsets checked', comparisons)


def separable(boxes):
    """Prove that recursively cutting between actual grid rectangles suffices."""
    if len(boxes) <= 1:
        return True
    for side in (0, 1):
        ordered = sorted(boxes, key=lambda z: z[side])
        right = -1
        for j, box in enumerate(ordered):
            if j and right <= box[side]:
                if separable(ordered[:j]) and separable(ordered[j:]):
                    return True
            right = max(right, box[side]+box[side+2]*box[side+4])
    return False


def all_splits():
    hist = Counter()
    for d in range(3, 8):
        for g in range(1, 4):
            for ell in range(d*d*g+1):
                for cuts in (False, True):
                    limit = (paper.cut_limit if cuts else paper.real_limit)(d, g, ell)
                    for k in range(limit+2):
                        layout = paper.plan(d, g, k, ell, guillotine=cuts)
                        if k > limit:
                            assert layout is None
                            hist['rejected one above'] += 1
                            continue
                        I = paper.Instance(*paper.board(d, g), k, ell)
                        assert layout is not None and paper.check(I, layout)
                        assert len(layout) <= (7 if cuts else 8)
                        blocks = expanded(I, layout)
                        assert (k+ell == 0 and not blocks) or geometric(I, blocks)
                        if cuts:
                            assert len(blocks) == len(layout) and separable(blocks)
                        hist['full cuts' if cuts else 'real packings'] += 1
                        hist[f'{len(layout)} records'] += 1
    assert hist['8 records'] > 0 and hist['7 records'] > 0
    for kind in ('real packings', 'full cuts', 'rejected one above', '8 records'):
        print('All-split audit', kind, hist[kind])
    # Four-record cores with n>0 release one additional unit per n.
    # A width near the release boundary and each remainder are checked.
    for d, g, q in ((3, 6, 5), (5, 9, 7), (8, 22, 19)):
        for e in range(d):
            for r in range(d):
                ell = d*d*q+d*e+r
                limit = paper.real_limit(d, g, ell)
                for k in {0, limit, limit//2, max(0, limit-1)}:
                    I = paper.Instance(*paper.board(d, g), k, ell)
                    layout = paper.plan(d, g, k, ell)
                    assert geometric(I, expanded(I, layout))
    # Test truncation without expansion at both endpoints, including
    # the eight-record construction and counts far below its maximum.
    large = 0
    for n in (8, 64, 512, 1024):
        q = 1 << n
        d = 4*q+5
        g = q+1
        ell = d*d*q+d*(q+1)+(d-2)
        for cuts, limit in ((False, paper.real_limit(d, g, ell)), (True, paper.cut_limit(d, g, ell))):
            for k in (0, 1, limit//2, limit-2, limit-1, limit):
                I = paper.Instance(*paper.board(d, g), k, ell)
                records = paper.plan(d, g, k, ell, guillotine=cuts)
                assert records is not None and paper.check(I, records)
                assert len(records) <= (7 if cuts else 8)
                if not cuts and k == limit:
                    assert len(records) == 8
                large += 1
    print('Unexpanded all-split checks', large)


def main():
    stats = Counter()
    for d in range(3, 10):
        for g in range(2, 14):
            for q in range(1, g):
                for e in range(1, min(q, d-2)+1):
                    params = d, g, q, e
                    verify_record(paper.sharp(*params), params, paper.shortest(*params), stats, True)
    for n in (0, 1, 2, 7, 16, 64, 256, 1024):
        m = 1 << n
        for z in (0, 1):
            params = 2*m+1, m+z+1, m+z, m
            I, recs = paper.sharp(*params), paper.shortest(*params)
            verify_record(I, params, recs, stats, False)
            assert len(recs) == 4+z and I.k-paper.cut_limit(*params[:2], I.ell) == m
            assert max(*I, I.k+I.ell+1) < 1 << (4*n+7)
            assert n+1 <= sum(v.bit_length() for v in I) <= 6*(4*n+7)
    for key in sorted(stats):
        print(key, stats[key])
    figures()
    field_scope()
    collision_regressions()
    exact_inputs()
    all_splits()


if __name__ == '__main__':
    main()
