"""Close the middle ranks. Run after rank-survivors.py and marked-run.sh."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

classify = '--classify' in sys.argv
target = 268 if classify else 269

if not __debug__:
    raise RuntimeError("assertions are required")
here = Path(__file__).resolve().parent
packed = json.loads((here / 'rank-survivors-cache.local.json').read_text())
assert len(packed['inputs']) == 20
for name, digest in packed['inputs'].items():
    assert sha256((here / Path(name).name).read_bytes()).hexdigest() == digest, name


def tables(rows):
    return [{(tuple(v), mask): x for v, mask, x in t} for t in rows]


tabs = {int(q): tables(t) for q, t in packed['tables'].items()}
prior = tables(packed['restriction'])
caps = {2: json.loads((here / 'survivor-caps.json').read_text())['rank_two']}
for line in (here / 'rank-three-exact.txt').read_text().splitlines():
    if 'by stable-pair budgets' in line:
        caps[int(line.split()[1])] = list(map(int, line.split(':')[1].split()))
assert set(caps) == set(tabs) == {2, 3, 4}
assert all(len(row) == 57 for row in caps.values())
interaction = runpy.run_path(str(here / 'paired-survivor.py'))['interaction']
vectors = sorted({v for t in tabs.values() for row in t for v, mask in row})
pairs = [(v, w, interaction(v, w)) for v in vectors for w in vectors
         if interaction(v, w) is not None]


def side(q, c, v, mask):
    key = v, mask
    x = tabs[q][c].get(key, -1)
    return min(x, prior[c].get(key, x), caps[q][c + 8] - 16)


def signature(v):
    return int(''.join(map(str, sorted(v))))


def recut(v, w, cost):
    return (cost == 12 or (classify and cost == 14)) and any(v[i] == 6 and v[5-i] == w[5-i] == 3 for i in range(6))


def shift_six(v, w, p, q, a, b):
    # Move one step toward the side with the six. The affected
    # unit pair has coefficient three in both new directions.
    if p != 3 or q != 2 or 6 not in v:
        return False
    j = 5 - v.index(6)
    return caps[2][a+4] + caps[3][b+12] - 16 + 3*(v[j]+w[j]) < target


def requirements():
    needs, counts, shifted, steps = {}, Counter(), 0, 0
    for p, q in ((2, 3), (3, 3), (3, 4), (4, 4)):
        for a in range(4*p, 49-4*q):
            for b in range(4*q, 49-a):
                assert tabs[p][a] and tabs[q][b]
                base = caps[p][a+8] + caps[q][b+8] - 32
                for v, w, (ev, ew, m) in pairs:
                    if base + m < target:
                        continue
                    x, y = side(p, a, v, ew), side(q, b, w, ev)
                    if min(x, y) < 0 or x + y + m < target:
                        continue
                    if recut(v, w, a) or recut(w, v, b):
                        r, s = (p, q) if recut(v, w, a) else (q, p)
                        assert r == 3 and s in (3, 4)
                        c = a if recut(v, w, a) else b
                        assert caps[4][c+12] + caps[s-1][52-c] - 16 < target
                        shifted += 1
                        continue
                    if classify and (shift_six(v,w,p,q,a,b) or shift_six(w,v,q,p,b,a)):
                        steps += 1
                        continue
                    counts[p+q, a+b] += 1
                    if (a, -p) <= (b, -q):
                        key, other = (p, a, signature(v)), y
                    else:
                        key, other = (q, b, signature(w)), x
                    need = target + 16 - m - other
                    needs[key] = min(needs.get(key, need), need)
    print('recuts', shifted)
    if classify:
        print('shifts toward six', steps)
    for key, count in sorted(counts.items()):
        print('rank and outward cost', *key, 'rows', count)
    return needs


def read_search(path):
    floor, high, done = {}, {}, set()
    q = None
    for line in path.read_text().splitlines():
        f = line.split()
        if f[0] == 'rank':
            assert q is None
            q = int(f[1])
            assert q in caps and q not in done
            assert int(f[3]) == (18 if q == 2 else 24)
        elif f[0] == 'floor':
            floor[q, int(f[1])] = int(f[2])
        elif f[0] == 'high':
            c, sig, score = map(int, f[1:])
            assert score >= floor[q, c]
            high[q, c, sig] = score
        else:
            assert f == ['complete', '1'] and q is not None
            done.add(q)
            q = None
    assert done == ({3,4} if classify else set(caps)) and q is None
    return floor, high


needs = requirements()
floor, high = read_search(here / ('classify.txt' if classify else 'marked-side.txt'))
if '--audit' in sys.argv:
    assert (floor, high) == read_search(here / ('classify-audit.txt' if classify else 'marked-audit.txt'))
for (q, c, sig), need in sorted(needs.items()):
    upper = high.get((q, c, sig), floor[q, c]-1)
    print('test', q, c, sig, upper, need)
    assert upper < need
assert needs
print('closed', len(needs), 'tests, ceiling', target-1)
