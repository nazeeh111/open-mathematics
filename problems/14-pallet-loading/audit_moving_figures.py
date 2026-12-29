"""Match the literal TikZ diagrams in moving-runs.tex with individual tiles.

Run with python3 -B audit_moving_figures.py beside the manuscript, using
the same project modules as audit_moving_runs.py. No TeX runtime is needed.
"""
from collections import Counter, defaultdict
from pathlib import Path
import ast
import re

from audit_moving_runs import board, rectangles


def tile_list(p):
    """Expand individual tile addresses. Detect overlap by column events."""
    tiles, events = [], defaultdict(list)
    for i in range(p.count):
        g = p.tile_at(i)
        assert 0 <= g.x < g.x+g.w <= p.W and 0 <= g.y < g.y+g.h <= p.H
        assert (g.w, g.h) in ((p.a, p.b), (p.b, p.a))
        tiles.append((g.x, g.y, g.w, g.h))
        events[g.x].append(i)
        events[g.x+g.w].append(i)
    live = set()
    for x in sorted(events):
        live.symmetric_difference_update(events[x])
        intervals = sorted((tiles[i][1], tiles[i][1]+tiles[i][3]) for i in live)
        assert all(b <= c for (_, b), (c, _) in zip(intervals, intervals[1:]))
    assert not live and len(set(tiles)) == p.count
    return tiles


def column(tiles, x):
    return sorted((y, h, l % w) for l, y, w, h in tiles if l <= x < l+w)


def tracks(tiles, a, x):
    return [y//a for y, h, _ in column(tiles, x) if h == a]


def small(fig):
    p = board(2, 1, 2)
    assert (p.a, p.b, p.W, p.H, p.count) == (3, 7, 43, 26, 53)
    tiles = tile_list(p)
    drawn = []
    grids = re.findall(r'\\tilegrid' + r'\{(\d+)\}'*6, fig)
    for g in grids:
        x, y, w, h, C, R = map(int, g)
        drawn.extend((x+i*w, y+j*h, w, h) for i in range(C) for j in range(R))
    assert len(grids) == 12 and Counter(drawn) == Counter(tiles)
    columns = [int(x) for x in re.search(r'\\foreach \\x in \{([0-9,]+)\}', fig)[1].split(',')]
    assert columns == list(range(1, p.W, p.b))
    matrix = [(int(j), list(map(int, ks.split(',')))) for j, ks
              in re.findall(r'(\d+)/\{([0-9,]+)\}', fig)]
    assert matrix == [(j, tracks(tiles, p.a, x)) for j, x in enumerate(columns)]
    assert all(len(v) == 4 for _, v in matrix)
    assert [j for j, v in matrix if 4 in v] == [2, 4, 5]
    assert p.W*p.H-sum(w*h for x, y, w, h in tiles) == 5
    print("Figure 1:", len(grids), "grids,", len(tiles), "tiles, 24 occupied tracks")


def stacks(fig, p, tiles):
    X = 7080
    assert re.search(r'\{0/7079,1/7080,2/7081\}', fig)
    drawn = defaultdict(list)
    for c, y, e, n, color in re.findall(r'\\stackpiece' + r'\{(\d+)\}'*4 + r'\{(\w+)\}', fig):
        c, y, e, n = map(int, (c, y, e, n))
        if color == 'black':
            assert (c, y, e, n) == (1, 262, 274, 0)
            continue
        if color == 'tileh':
            assert e-y == (n+1)*p.a
            drawn[c].extend((u, p.a, color) for u in range(y, e, p.a))
        else:
            assert color in ('deep', 'tilev') and n == 0 and e-y == p.b
            drawn[c].append((y, p.b, color))
    for c in range(3):
        actual = [(y, h, 'tileh' if h == p.a else 'deep' if phase > p.s else 'tilev')
                  for y, h, phase in column(tiles, X+c-1)]
        assert actual == drawn[c]
    for lo, hi in ((X-4*p.b, X), (X+1, X+1+4*p.b)):
        ref = column(tiles, lo)
        assert all(column(tiles, x) == ref for x in range(lo, hi))
    assert r'\foreach \y in {233,363}' in fig
    assert (233, 363) == (18*p.a-1, 28*p.a-1)
    assert (p.b+(p.h-1)*p.a, 2*p.b) == (222, 236)
    assert (p.b+(p.h+p.d)*p.a, 2*p.b+(p.d+1)*p.a) == (352, 366)
    assert 326 == p.b+16*p.a and 144 == p.b+2*p.a
    assert r'\foreach \y/\k in {5.30/27,4.55/17}' in fig
    masks = {k: set() for k in (17, 27)}
    for y, left, right in re.findall(r'\\tracebit\{([0-9.]+)\}\{(\d+)\}\{(\d+)\}', fig):
        k = {'4.55': 17, '5.30': 27}[y]
        masks[k].update(range(int(left), int(right)))
    assert p.W == 120*p.b+1
    for j, x in enumerate(range(0, p.W, p.b)):
        v = tracks(tiles, p.a, x)
        for k in masks:
            assert (k in v) == (j in masks[k])
    assert r'\fill[deep] (5,2.16) rectangle (9,2.91) (0,1.41) rectangle (4,2.16);' in fig
    assert r'in {56,...,64}' in fig
    assert masks[17] & set(range(56, 65)) == set(range(56, 60))
    assert masks[27] & set(range(56, 65)) == set(range(61, 65))
    print("Figure 2: three stacks, 944 neighboring columns and 242 track bits")


def words(fig, p, tiles):
    rows = re.findall(r'\\wordline\{(\d+)\}\{([PR_0-9]+)\}' + r'\{(\d+)\}'*4, fig)
    assert len(rows) == 18
    marks = [x for x in range(0, p.W, p.b) if sum(h for y, h, z in column(tiles, x)) < p.H]
    assert len(marks) == 17 and marks[8] == 7080
    perm = []
    old = None
    for j, (ri, name, first, last, start, length) in enumerate(rows):
        assert int(ri) == j
        left, right, start, length = map(int, (first, last, start, length))
        x = 0 if j == 0 else marks[j-1]+1
        expected_name = '0' if not j else ('P_' if j % 2 else 'R_') + str((j+1)//2)
        assert name == expected_name
        actual = ''.join('ED'[f] for y, h, f in column(tiles, x) if h == p.a)
        assert actual == 'E'*left+'D'*(right-left)+'E'*(18-right)
        if old is not None:
            changed = [k for k, (l, r) in enumerate(zip(old, actual)) if l != r]
            assert changed == list(range(start, start+length))
            assert length == p.d+j % 2
        if j % 2:
            perm.append(start)
        old = actual
    assert perm == [4, 5, 3, 6, 2, 7, 1, 8, 0]
    assert ','.join(map(str, perm)) in fig
    print("Figure 3: 18 words, 324 letters, 17 changed blocks and the permutation")



def arithmetic(expr, env):
    """Read the small table's literal additive and product expressions only."""
    source = re.sub(r'(?<=[A-Za-z)])(?=[A-Za-z])', '*', expr)
    def number(node):
        if isinstance(node, ast.Name):
            return env[node.id]
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.BinOp):
            u, v = number(node.left), number(node.right)
            if isinstance(node.op, ast.Add):
                return u+v
            if isinstance(node.op, ast.Sub):
                return u-v
            if isinstance(node.op, ast.Mult):
                return u*v
        raise ValueError(source)
    return number(ast.parse(source, mode="eval").body)


def table_from_source(src):
    tab = src.split(r'\begin{tabular}')[-1].split(r'\end{tabular}')[0]
    intervals = re.findall(r'\\\(\[([^,]+),(.+?)\)\\\)', tab)
    assert len(intervals) == 20
    families = [a+b for a, b in zip(intervals[::2], intervals[1::2])]
    cases = 0
    for beta in (2, 3, 4, 7, 8):
        for s in (1, 2, 3, 8):
            for extra in (0, 2):
                d = (beta-1)*s+2
                p = board(beta, s, d, extra)
                a, b, H = p.a, p.b, p.H
                expected = Counter((g.x, g.x+b*g.columns, g.y, g.y+a*g.rows)
                                   for g in rectangles(p) if g.w == b)
                seq = [0]*s if beta % 2 == 0 else []
                seq += [1, 0]*(((beta-1)//2)*s)
                bands = [beta//2, (beta-1)//2]
                X = (a-1)*b
                seen = Counter()
                previous = [0, 0]
                for i, top in enumerate(seq, 1):
                    J = bands[top]
                    v = previous[top]
                    z, c = divmod(v, J)
                    previous[top] += 1
                    u = J*s-v
                    U = u*a+J*b
                    w = p.h-i-u
                    repeat = i < len(seq) and top == seq[i]
                    r = 1 if beta % 2 == 0 and i <= s else i
                    F = X+(a-1+(a if repeat else 0))*b
                    Y = X+(i+z)*b
                    env = dict(U=U, X=X, Y=Y, Z=Y+b, F=F,
                               T=X+(a-1)*b+1 if repeat else F+1,
                               G=X+a*b if repeat else F, w=w,
                               A=(u-1)*a+(J-1-c)*b,
                               B=U+(d+r)*a, C=U+(d+i)*a+b,
                               H=H, a=a, b=b, u=u, d=d)
                    parsed = [tuple(arithmetic(t, env) for t in row) for row in families]
                    if i == 1:
                        parsed.extend(((0, X, 0, u*a), (0, X, U+b, U+b+(d+1)*a),
                                       (0, X, H-w*a, H)))
                    for l, right, lo, hi in parsed:
                        assert l <= right and lo <= hi
                        if top:
                            lo, hi = H-hi, H-lo
                        if l != right and lo != hi:
                            seen[l, right, lo, hi] += 1
                    X = F
                low = (bands[0]+1)*b
                seen[X+1, p.W, low, low+(d+p.h)*a] += 1
                assert seen == expected, (p, seen-expected, expected-seen)
                cases += 1
    print("Table:", len(families), "literal grid families checked for", cases, "pallets")


def plot(fig):
    from audit_return_blocks import check
    p = board(15, 7, 198)
    assert (p.a, p.b) == (106, 20989)
    points = check(p, False, False, Counter())
    marks = re.findall(r'\\witness\{([^}]+)\}\{([^}]+)\}\{(\w+)\}\{(\w+)\}', fig)
    assert len(marks) == 3
    assert r'\foreach \zz in {0,...,6}' in fig
    assert r'\foreach \rr in {0,...,5}' in fig
    assert r'(106*(#1)+\zz-106)/1485' in fig and r'(#2)/198+.25' in fig
    assert r'\foreach \w in {7,9}' in fig
    groups, drawn = set(), set()
    for ix, (iexpr, cexpr, color, fill) in enumerate(marks):
        assert (color, fill) == (('clay', 'white') if ix == 1 else ('deep', 'deep'))
        for z in range(7):
            for r in ([6] if ix == 2 else range(6)):
                def expr(t):
                    return arithmetic(t.replace(r'\zz','z').replace(r'\rr','r'), dict(z=z, r=r))
                i, c = expr(iexpr), expr(cexpr)
                j = 106*i+z
                ref_layer, ref_idx, w = points[z, ix == 1, r][0]
                assert (j, c) == (ref_layer, ref_idx)
                assert (j-106)//1485 == z and (4*c+198)//(4*198) == w
                assert (z, w) not in groups
                groups.add((z, w))
                drawn.add((j, c))
    assert len(drawn) == 91
    assert groups == {(z, w) for z in range(7) for w in range(1, 16) if w not in (7, 9)}
    print("Figure 4: all 91 points verified by track changes in an optimum of", p.count, "tiles")


def audit():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    src = Path(__file__).with_name("moving-runs.tex").read_text()
    first, second, third, fourth = re.findall(r'\\begin\{figure\}(.*?)\\end\{figure\}', src, re.S)
    small(first)
    p = board(3, 4, 9)
    assert (p.a, p.b, p.q, p.W, p.H, p.count) == (13, 118, 120, 14161, 588, 5428)
    tiles = tile_list(p)
    stacks(second, p, tiles)
    words(third, p, tiles)
    print("First three figures checked using", 53+p.count, "individual tile addresses")
    plot(fourth)
    table_from_source(src)


if __name__ == "__main__":
    audit()
