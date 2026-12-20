"""Two sign-lift tests with graph action. Verify the saved pairs or replay both enumerations."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
import math
from pathlib import Path

from check_pair import check, all_lags

if not __debug__:
    raise SystemExit("Assertions are required.")
ROOT = Path(__file__).resolve().parents[1]
FILE = ROOT/'evidence'/'graph-signs.json'
COSINES = ROOT/'evidence'/'cosines.txt'
R = 25846362
SIZE = (236, 6561, 19683)


def book():
    r = FILE.read_bytes()
    assert sha256(r).hexdigest() == 'e3cb66efa4a0cf5ea12873f158a06a4c80b23e36d5702c1090bfd474ad3fdb32'
    return json.loads(r)


def crt(r, j):
    return (37*r + 297*j) % 333


def conditions(d):
    for k, h in (('nine', 9), ('project', 111)):
        a, b = d[k]
        assert len(a) == len(b) == h and sum(a) == sum(b) == 1
        assert all_lags(a, b) == [668*(j == 0) - 666//h for j in range(h)]
    assert d['nine'] == [[-11,-5,1,7,-5,1,17,-5,1], [-7,1,1,1,1,1,1,1,1]]
    x, y = d['nine']
    assert [sum(t*t for t in v) for v in (x, y)] == [537, 57]
    for w, u in zip(d['nine'], d['project']):
        assert all(u[i] == u[10*i % 111] for i in range(111))
        assert [u[37*t] for t in range(3)] == [1, -3, 3]
        assert all(sum(w[t::3]) == sum(u[t::3]) for t in range(3))
    def fixes(i, v):
        for name in ('nine', 'project'):
            a = d[name][i]
            m = sum(j*t for j, t in enumerate(a))
            if any(t != a[(m + v*(j-m)) % len(a)] for j, t in enumerate(a)):
                return False
        return True
    pairs = {(v, u) for v in range(1, 333) if math.gcd(v, 333) == 1 and fixes(0, v)
             for u in (v, 333-v) if fixes(1, u)}
    action = {crt(1+3*g, h) for g in range(3) for h in (1,10,26)}
    assert pairs == {(v, v) for v in action}
    for name in ('nine', 'project'):
        for w in d[name]:
            assert all(t == w[v*j % len(w)] for v in action for j, t in enumerate(w))

    # Count t = 0 by multiplying the twelve lists of allowed triples.
    a = d['project'][0]
    reps = [pow(2,h,37) for h in range(12)]
    data = [[a[crt(t,j) % 111] for j in reps] for t in range(3)]
    assert data[1][:2] == [-3, 1]
    origin = tuple(1 if x[j] % 6 == 1 else -1 for j in (0,3,6))
    choices = Counter([origin])
    for u in data[0]:
        new = Counter()
        for v in product((-1,1), repeat=3):
            if sum(v) != u:
                continue
            for w, k in choices.items():
                new[tuple(y+3*z for y, z in zip(w, v))] += k
        choices = new
    exps = [sum(abs(z) == 1 for z in w) for w in data[1:]]
    assert (choices[tuple(x[::3])], 3**(exps[0]-1), 3**exps[1]) == SIZE
    assert sum(abs(z) == 1 for j, z in enumerate(d['project'][1]) if j%37) == 3*28


def decode(a):
    assert len(a) == 333 and set(a) == set('+-')
    return [1 if t == '+' else -1 for t in a]


def frequency(a, s, turn, cs):
    x = sum(cs[(s*i + turn) % 333]*t for i, t in enumerate(a))
    y = sum(cs[(s*i + turn + 111) % 333]*t for i, t in enumerate(a))
    return 4*(x*x+x*y+y*y)


def verify():
    d = book()
    conditions(d)
    _, *cs = map(int, COSINES.read_bytes().split())
    assert len(cs) == 333
    words = set()
    errors = []
    peaks = {83:[], 85:[]}
    counts = Counter()
    for key, lo, lag, a, b in d['reject']:
        pair = [decode(a), decode(b)]
        assert (a, b) not in words
        words.add((a, b))
        counts[key, lo] += 1
        h = 121 if key == 83 else 232
        for i, w in enumerate(pair):
            assert all(w[j] == w[h*j % 333] for j in range(333))
            for name, size in (('nine',9), ('project',111)):
                assert [sum(w[j::size]) for j in range(size)] == d[name][i]
        assert pair[0][crt(1,2)] == -1
        report = check(pair)
        assert report['sums'] == [1,1] and not report['accepted']
        assert all((v+2)%12 == 0 for v in report['correlations'][1:])
        assert report['failed_lags'][0] == lag
        errors.append(len(report['failed_lags']))
        for j in range(12):
            for k in range(3):
                s = 37*(1+3*k)+9*pow(2,j,37)
                assert frequency(pair[0], s, -222*k, cs) <= 3*R*R
        assert any(frequency(pair[1], s, 0, cs) > 3*R*R for s in range(1,167))
        # A second bound uses the integer autocorrelation instead of complex coordinates.
        mask = int(b.replace('+','0').replace('-','1'), 2)
        pair_mask = mask | (mask << 333)
        C = [333-2*((mask ^ (pair_mask>>s)) & ((1<<333)-1)).bit_count() for s in range(1,167)]
        offset = 333000000 - 2*sum(map(abs,C))
        peaks[key].append(offset + 2*max(sum(t*cs[k*j%333] for j,t in enumerate(C,1))
                                          for k in range(1,167)))
    lower = [min(peaks[k]) for k in (83,85)]
    assert lower == [888456164,781038652]
    print('Minimum peak power bounds in millionths', lower)
    assert len(words) == 180 and min(errors) == 174
    intervals = iter(d['intervals'])
    for key, g, keep, hit, exact in [(83,1,2958224,155,97),(85,2,2872229,137,83)]:
        total = [0,0,0,0]
        for a, b in [(0,1)]+[(j,min(j+8,SIZE[0])) for j in range(1,SIZE[0],8)]:
            row = next(intervals)
            assert row[:5] == [key,g,a,b,(b-a)*SIZE[1]*SIZE[2]]
            assert 0 <= row[9] <= row[8] and row[10] == 0
            assert counts.pop((key,a),0) == row[9]
            for j, k in enumerate((4,5,8,9)):
                total[j] += row[k]
        assert total == [30477078468,keep,hit,exact]
        print('Graph action', g, total)
    assert not counts and next(intervals, None) is None
    print('Rechecked', len(words), 'sign pairs. Minimum failed lags', min(errors))


def expand(blocks):
    assert len(blocks) == 6 and all(0 <= x < 1<<64 for x in blocks)
    a = sum(x << (64*i) for i, x in enumerate(blocks))
    assert not a>>333
    return ''.join('-' if a>>j & 1 else '+' for j in range(333))


def inputs(d, row):
    key, g, a, b = row[:4]
    v = [key,g,a,b,0]
    for x, r in zip(d['nine'], d['project']):
        v += x+r
    return COSINES.read_bytes()+b'\n'+(' '.join(map(str, v))+'\n').encode()


def compare(d, row, text, independent):
    key, g, a, b = row[:4]
    lines = text.splitlines()
    assert lines[1] == 'blocks 0 '+' '.join(map(str, SIZE))
    found = []
    if independent:
        assert lines[0] == f'trial {key}'
        assert lines[-1] == 'audit '+' '.join(map(str, row))
        for z in lines[2:-1]:
            tag, x, y, lag, value = z.split()
            assert tag == 'hit' and int(lag)>0 and int(value) != -2
            found.append([key,a,int(lag),x,y])
    else:
        assert lines[0] == f'rank {key} 28 19'
        assert lines[-2] == f'visit 0 {row[4]} retained {row[5]}'
        tag, *v = lines[-1].split()
        w = list(map(int, v))
        assert tag == 'end' and len(w) == 16
        assert w[:-2] == row[:8]+[row[5],row[5],0]+row[8:]
        for z in lines[2:-2]:
            kind, index, lag, *p = z.split()
            assert kind == 'reject' and 1 <= int(index) <= row[5]
            x = list(map(int,p))
            found.append([key,a,int(lag),expand(x[:6]),expand(x[6:])])
    expected = [r for r in d['reject'] if r[:2] == [key,a]]
    assert sorted(found) == sorted(expected) and len(found) == row[9]


def replay(cache):
    d = book()
    for row in d['intervals']:
        key, g, a, b = row[:4]
        path = cache.folder/f'graph-{key}-{a}-{b}.txt'
        path.write_bytes(inputs(d, row))
        for check_name in ('graph_lift','check_graph_lift'):
            exe = cache.compile(check_name)
            result = cache.job(f'{check_name}-{key}-{a}-{b}',[exe],stdin=path,err=None)
            compare(d, row, result.read_text(), check_name.startswith('check_'))


if __name__ == '__main__':
    verify()
