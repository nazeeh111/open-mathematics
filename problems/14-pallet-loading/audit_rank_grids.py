"""Test the stack projection, sparse recovery, panel transfer and 52-band word.

The first two checks intentionally rebuild from small, explicit, earlier
packings. The 312-grid symbolic verification is independent of search.
Run with Python 3.10+ and assertions enabled.
"""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd

import crossing_times as old
import rank_grids as rg
from rank_grids import Certificate, Panel, Grid


SAMPLES = (
    (1834, 223, 34, 31, 388),
    (3508, 440, 65, 31, 766),
    (3191, 419, 31, 59, 731),
    (3218, 720, 35, 51, 1298),
    (4865, 636, 31, 90, 1109),
    (7628, 1700, 35, 121, 3062),
    (15638, 5117, 92, 81, 10738),
    (6654, 866, 64, 61, 1476),
    (12998, 1720, 125, 61, 2932),
    (12381, 1678, 61, 119, 2862),
    (10853, 2700, 65, 96, 4696),
    (18725, 2532, 61, 180, 4318),
    (25543, 6340, 65, 226, 11024),
    (25904, 859, 127, 121, 1448),
    (50588, 1706, 248, 121, 2876),
    (48154, 1664, 121, 236, 2806),
    (41212, 2658, 128, 189, 4528),
    (72838, 2511, 121, 357, 4234),
    (97020, 6242, 128, 445, 10632),
    (99784, 3398, 247, 241, 5696),
    (197148, 6772, 488, 241, 11352),
    (192314, 6688, 241, 476, 11212),
    (948, 741, 25, 21, 1338),
    (1447, 1146, 21, 38, 2078),
    (4679, 409, 31, 57, 1083),
)
OPENING = (141275217,549665,10584,10565,694456)


def cover(args, grids, repetitions=1):
    return Certificate(False,(Panel(args[1]//repetitions,repetitions,tuple(grids)),))


def grid_runs(tiles):
    """Group equal stacks by consecutive starts."""
    starts = defaultdict(list)
    for x,y,w,h,rows in tiles:
        starts[y,w,h,rows].append(x)
    out = []
    for (y,w,h,rows), xs in sorted(starts.items()):
        left = -2*w
        for x in sorted(xs):
            if x != left+w:
                out.append(Grid(x,y,w,h,1,rows))
            else:
                out[-1] = out[-1]._replace(cols=out[-1].cols+1)
            left = x
    return out


def gaps(W,H,tiles):
    """List single-column maximal gaps by sweeping actual tile ends."""
    ends = defaultdict(list)
    ends[0] = []
    ends[W] = []
    for i,(x,y,w,h) in enumerate(tiles):
        ends[x].append((1,i))
        ends[x+w].append((-1,i))
    opened = set()
    prev = 0
    for x in sorted(ends):
        y0 = 0
        spans = sorted((tiles[t][1],tiles[t][3]) for t in opened)
        for y,h in spans + [(H,0)]:
            assert y0 <= y
            if y0 < y:
                for u in range(prev,x):
                    yield u,y0,1,y-y0
            y0 = y+h
        for sign,i in ends[x]:
            if sign > 0:
                opened.add(i)
            else:
                opened.remove(i)
        prev = x
    assert not opened


def ranks(y,a,b):
    i = y*pow(a,-1,b) % b
    j = (y-i*a)//b
    assert j >= 0 and i*a+j*b == y
    return i,j


def projected(args, plan, info, tiles, holes):
    """Thin each orientation and check every omitted gap and rank."""
    W,H,a,b,n = args
    g = gcd(plan.m0,plan.n0)
    m,v = plan.m0//g, plan.n0//g
    for x,y,w,h in holes:
        i,j = ranks(y,a,b)
        I,J = ranks(y+h,a,b)
        assert (I-i)*a+(J-j)*b == h
        assert (I-i)%m == 0 and (I-i)//m > 0 and (J-j) == -v*((I-i)//m)
    stacks = []
    groups = defaultdict(list)
    for x,y,w,h in tiles:
        i,j = ranks(y,a,b)
        tall = h == a
        rank, step = (i,m) if tall else (j,v)
        if rank % step != step-1:
            continue
        Y = (i//m)*m*a + (j//v)*v*b
        k = i//m if tall else j//v
        groups[tall,k].append(x)
        stacks.append((x,Y,w,h,m if tall else v))
    for tall,size,w in ((True,info.gR,b),(False,info.gT,a)):
        for k in range(size):
            starts = sorted(groups[tall,k])
            if tall:
                assert all(x+w <= y for x,y in zip(starts,starts[1:]))
                assert W-len(starts)*w == plan.d*plan.T
            else:
                assert starts[0] == 0 and starts[-1]+w == W
                assert all(x < y <= x+w for x,y in zip(starts,starts[1:]))
                assert len(starts)*w-W == plan.d*plan.R
    boxes = grid_runs(stacks)
    assert len(boxes) <= info.stack_grids and rg.verify(*args,cover(args,boxes))
    # Charge each interior grid start to its two ranks and its level.
    covered = set()
    contact = defaultdict(list)
    for k in range(info.gR):
        starts = sorted(groups[True,k])
        contact[True,k] = list(zip([0]+[x+b for x in starts],starts+[W]))
    for k in range(info.gT):
        starts = sorted(groups[False,k])
        contact[False,k] = [(y,x+a) for x,y in zip(starts,starts[1:])]
    for x,y,w,h,cols,rows in boxes:
        if x == 0:
            continue
        i,j = x%b,(-x)%a
        level,rem = divmod(x+(i+j)*plan.Z+j,a*b)
        assert not rem and 1 <= level <= info.q
        P,Q = ranks(y,a,b)
        tall = h == a
        if tall:
            own,size = P//m,info.gT
        else:
            own,size = Q//v,info.gR
        eligible = [k for k in range(size) if any(
            l <= x <= r for l,r in contact[not tall,k])]
        assert eligible
        for partner in eligible:
            tag = tall,own,partner,level
            assert tag not in covered
            covered.add(tag)
    return boxes


def dense(W,H,w,h,sparse,holes):
    """Invert mixed differences of the remainder by residue classes."""
    corners = Counter()

    def add(x,y,c,r,sign):
        corners[x,y] += sign
        corners[x+c,y+r] += sign
        corners[x+c,y] -= sign
        corners[x,y+r] -= sign

    add(0,0,W,H,1)
    for x,y,u,v,c,r in sparse:
        add(x,y,u*c,v*r,-1)
    for x,y,u,v in holes:
        add(x,y,u,v,-1)
    yield from corner_grids(w,h,corners)


def corner_grids(w,h,corners):
    """Sweep lattice rows, continuing each unchanged maximal interval."""
    changes = defaultdict(lambda: defaultdict(list))
    for (x,y),value in corners.items():
        if value:
            changes[x%w,y%h][y].append((x,value))
    for rows in changes.values():
        change = Counter()
        opened = {}
        for y,updates in sorted(rows.items()):
            for x,value in updates:
                change[x] += value
                if not change[x]:
                    del change[x]
            ranges = {}
            left = None
            for x,v in sorted(change.items()):
                if v == 1:
                    assert left is None
                    left = x
                else:
                    assert v == -1 and left is not None
                    ranges[left,x] = opened.pop((left,x),y)
                    left = None
            assert left is None
            for (x,X),Y in opened.items():
                yield Grid(x,Y,w,h,(X-x)//w,(y-Y)//h)
            opened = ranges
        assert not opened and not change


def sweep(stats):
    # Enumerate all 4 by 4 binary start patterns with an offset residue pair.
    for mask in range(1 << 16):
        def bit(i,j):
            return (mask >> (4*j+i)) & 1 if i in range(4) and j in range(4) else 0
        corners = {}
        for j in range(5):
            for i in range(5):
                value = bit(i,j)-bit(i-1,j)-bit(i,j-1)+bit(i-1,j-1)
                if value:
                    corners[3*i+1,5*j+3] = value
        got = 0
        grids = list(corner_grids(3,5,corners))
        assert len(grids) <= len(corners)
        for x,y,w,h,c,r in grids:
            assert x%w == 1 and y%h == 3
            for i in range(x//w,x//w+c):
                for j in range(y//h,y//h+r):
                    m = 1 << (4*j+i)
                    assert not (got&m)
                    got |= m
        assert got == mask
        stats["binary patterns"] += 1
        stats["swept grids"] += len(grids)
        stats["nonzero corners"] += len(corners)
    n = 2**2048
    corners = {(0,0):1,(8*n,0):-1,(8*n,n):1,(4*n,n):-1,
               (4*n,3*n):1,(0,3*n):-1}
    huge = list(corner_grids(2,1,corners))
    assert len(huge) == 2 and sum(g.cols*g.rows for g in huge)==8*n*n
    stats["large sweep count in bits"] = (8*n*n).bit_length()


def complementary(args,plan,info,tiles,holes):
    W,H,a,b,n = args
    # A sparse tile of height s has width t. The other tiles have width s.
    s,t = ((a,b) if plan.R*plan.m0 <= plan.T*plan.n0 else (b,a))
    sparse = grid_runs((x,y,w,h,1) for x,y,w,h in tiles if h == s)
    other = list(dense(W,H,s,t,sparse,holes))
    boxes = sparse+other
    assert len(sparse) <= info.sparse_grids and len(holes) <= info.gap_rectangles
    assert len(other) <= info.complementary_grids
    cert = cover(args,boxes)
    assert rg.verify(*args,cert)
    assert sorted(tiles) == sorted(cert.tile(i) for i in range(1,n+1))
    return len(sparse),len(other)


def transfer(source,plan,boxes,copies):
    """Move a projected panel to a larger instance with the same cut type."""
    W,H,a,b,n = source
    assert (plan.R,plan.T,plan.d,plan.m0,plan.n0) == (2,5,1,2,1)
    L = copies*64+11
    B = 5*L+2
    A = (B+5)//2
    Z = A*L
    U = 4*A*B-7*Z-2
    V = copies*(4*A+5*B)
    count,rem = divmod(U*V-copies*50,A*B)
    assert rem == 0
    args = U,V,A,B,count
    new, info = next(rg.bounds(*args))
    assert info.stack_grids is not None

    def cuts(a,b,Z,W):
        out = {0:(0,0,0),W:(4,5,2)}
        for l in (1,2,3):
            for i in range(6):
                for j in range(3):
                    x = l*a*b - (i+j)*Z - j
                    if 0 < x < W:
                        assert x not in out
                        out[x] = (l,i,j)
        return out

    c,d = cuts(a,b,plan.Z,W),cuts(A,B,Z,U)
    assert [c[x] for x in sorted(c)] == [d[x] for x in sorted(d)]
    rename = dict(zip(sorted(c),sorted(d)))
    for x,X in combinations(sorted(c),2):
        length = c[X][1]-c[x][1]
        assert (X-x == length) == (rename[X]-rename[x] == length)
    grids = []
    for x,y,w,h,cols,rows in boxes:
        i,j = ranks(y,a,b)
        Y = i*A+j*B
        dx,dy = (B,A) if h == a else (A,B)
        size,rem = divmod(rename[x+w*cols]-rename[x],dx)
        assert rem == 0
        grids.append(Grid(rename[x],Y,dx,dy,size,rows))
    cert = cover(args,grids,copies)
    assert rg.verify(*args,cert)
    for i in (1,count//copies,count//copies+1,count):
        x,y,w,h = cert.tile(i)
        assert 0 <= x < x+w <= U and 0 <= y < y+h <= V
    return count.bit_length()


def finite(stats):
    for args in SAMPLES:
        W,H,a,b,n = args
        previous = old.decide(*args)
        plan,info = next(rg.bounds(*args))
        assert previous and (plan.W,plan.H,plan.a,plan.b) == args[:4]
        layout = previous.layout()
        tiles = [layout.tile(i) for i in range(1,n+1)]
        holes = list(gaps(W,H,tiles))
        assert sum(g[-1] for g in holes) == W*H-n*a*b
        stats["small layouts"] += 1
        stats["tiles on small layouts"] += n
        if info.stack_grids is not None:
            boxes = projected(args,plan,info,tiles,holes)
            stats["projections"] += 1
            stats["projected grids"] += len(boxes)
        else:
            assert plan.d*plan.T <= info.L
            stats["outside the Farey condition"] += 1
        sparse,other = complementary(args,plan,info,tiles,holes)
        if W*H-n*a*b < min(a,b):
            cap = info.stack_grids or (info.sparse_grids + info.complementary_grids)
            assert cap <= 3*(info.q*info.L)**2
        assert info.sparse_grids + info.complementary_grids <= 4+14*info.L*plan.d*plan.T
        stats["sparse recoveries"] += 1
        stats["sparse grids"] += sparse
        stats["recovered grids"] += other
        if args == SAMPLES[-1]:
            assert (1083,57,1,5) in holes
            for t in (2,3,31,2**127,2**1024):
                bits = transfer(args,plan,boxes,t)
                stats["panel transfers"] += 1
                stats["largest panel-transfer count in bits"] = bits


def symbolic(stats):
    """Rebuild whole columns of letters, then match ranks over one event."""
    def coeff(cut):
        l,f,j = cut
        return l,4*l+f,15*(4*l+f)-j

    def before(a,b):
        return all(x <= y for x,y in zip(coeff(a),coeff(b)))

    words = [[rg._PATHS[c][0] for c in rg._WORD]]
    for h in rg._EVENTS:
        words.append([v ^ (h in rg._PATHS[c][1:]) for c,v in zip(rg._WORD,words[-1])])
    assert all(len(w)==52 and sum(w)==15 for w in words)
    runs = []
    widths = [[0]*3 for _ in range(2)]
    for k in range(52):
        phase = 0
        left = (0,0,0)
        for t,w in enumerate(words):
            v,r = w[k],sum(w[:k])
            if t+1 < len(words):
                after = words[t+1]
                if v == after[k] and r == sum(after[:k]):
                    continue
                h = rg._EVENTS[t]
                i,j = (phase,h-phase) if v else (h-phase,phase)
                assert 0 <= i <= 37 and 0 <= j <= 15
                l = -(-h//15)
                right = (l,l*15-h,j)
                if v != after[k]:
                    phase = h-phase
            else:
                assert phase == (37 if v else 15)
                right = (4,8,15)
            assert 0 <= r <= 15-v and before(left,right)
            l1,f1,j1 = left
            l2,f2,j2 = right
            assert (15*(l2-l1)+f1-f2 if v else 0) == j2-j1
            for i,(a,b) in enumerate(zip(coeff(left),coeff(right))):
                widths[v][i] += b-a
            runs.append((k,r,v,left,right))
            left = right
    assert runs == list(rg._runs()) and len(runs) == 312
    assert widths == [[148,888,13320],[60,360,4620]]
    tests = [0,0,0]
    for (k,r,v,a,b),(l,s,w,c,d) in combinations(runs,2):
        stats["symbolic pairs"] += 1
        if k+1 == l:
            if r+v <= s:
                tests[0] += 1
            elif before(b,c):
                tests[1] += 1
            elif before(d,a):
                tests[2] += 1
            else:
                raise AssertionError((k,l))
        elif k == l:
            assert before(b,c)
        else:
            assert l >= k+2 and r+v-s <= 15
    assert tests == [1273,0,868]
    stats["adjacent comparisons"] = sum(tests)


def families(stats):
    for d in (1,2,7,2**127+1,2**1024):
        for e in (19*d-1,19*d,23*d+3):
            R,T = 15,37
            L = d*R*T+1
            b = e*L+1
            a = b+e
            W = 4*a*b-(R+T)*d*a*L-d*R
            H = R*a+T*b
            n,rem = divmod(W*H-d*e*R*T,a*b)
            assert rem == 0
            for g in (1,7):
                for swap in (False,True):
                    for flip in (False,True):
                        w,h = W*g+g-1,H*g+g//2
                        args = (*( (h,w) if flip else (w,h) ),
                                *( (b*g,a*g) if swap else (a*g,b*g) ), n)
                        cert = rg.decide(*args)
                        if e < 19*d:
                            assert cert is False and rg.decide(*args,fractional=True) is False
                            stats["word exclusions"] += 1
                        else:
                            assert rg.verify(*args,cert)
                            for i in (1,2,n//2,n-1,n):
                                x,y,u,v = cert.tile(i)
                                assert (u,v) in (args[2:4],args[3:1:-1])
                                assert 0 <= x < x+u <= args[0] and 0 <= y < y+v <= args[1]
                            stats["word packings"] += 1
                        stats["largest word count in bits"] = max(
                            stats["largest word count in bits"],n.bit_length())


def original(stats):
    assert old.decide(*OPENING) is None
    cert = rg.decide(*OPENING)
    assert rg.verify(*OPENING,cert)
    assert len(cert.panels[0].grids)==312
    assert cert.tile(1)==(0,0,10584,10565)
    assert cert.tile(694456)==(141264633,539100,10584,10565)
    panel, = cert.panels
    first,*rest = panel.grids
    for bad in (False, None, tuple.__new__(Certificate,(False,)),
                Certificate(0,cert.panels), Certificate(False,()),
                Certificate(False,(tuple.__new__(Panel,(1,2)),)),
                Certificate(False,(Panel(panel.height,1,(tuple.__new__(Grid,(1,)),)),)),
                Certificate(False,(panel._replace(copies=True),)),
                Certificate(False,(panel._replace(copies=2),)),
                Certificate(False,(panel._replace(grids=panel.grids[1:]),))):
        assert not rg.verify(*OPENING,bad)
        stats["malformed certificates rejected"] += 1
    for bad in (first._replace(x=-1),first._replace(y=True),first._replace(dx=4),
                first._replace(cols=0),first._replace(cols=first.cols+1)):
        broken = panel._replace(grids=(bad,*rest))
        assert not rg.verify(*OPENING,Certificate(False,(broken,)))
        stats["malformed certificates rejected"] += 1
    for bad in (0,-1,True,1.0,694457):
        try:
            cert.tile(bad)
        except IndexError:
            continue
        raise AssertionError(bad)
    assert rg.decide(4,4,2,2,4) is None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    stats = Counter()
    symbolic(stats)
    original(stats)
    finite(stats)
    sweep(stats)
    families(stats)
    for key,value in sorted(stats.items()):
        print(key,value)
