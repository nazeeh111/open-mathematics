"""Check the 842 ranges for words whose autocorrelation is fixed by 10.

A summary is only a comparison target. Use --full with an empty
LIFT_CACHE to independently recompute both sets of counters.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from random import Random

from phase import check_input, trit_orbit
from runtime import where, run, digest

dim=[10,8,10,8,8,10,10,9,10,8,10,8,9,10,8,10,8,12]
pre=[(1,0,300),(0,0,100),(17,0,32),(17,22116,22224)]
def batches():
    for t,k in enumerate(dim):
        lo=0
        step={8:6561,9:3000,10:3200,12:800}[k]
        for a,b in sorted((a,b) for n,a,b in pre if n==t)+[(3**k,3**k)]:
            while lo<a:
                hi=min(a,lo+step)
                yield t,lo,hi
                lo=hi
            if b>a:yield t,a,b
            lo=b
        assert lo==3**k


def validate(job,v):
    assert len(v) == 65 and all(type(x) is int and x >= 0 for x in v)
    assert tuple(v[:3]) == job
    t, a, b, n, N, k, ns, first, systems, full, small, hits, wide, key, *data = v
    assert n in (24,26,28,30) and N == n + t%2 and k == dim[t]
    assert ns >= first >= systems and full >= small >= hits
    rk, H = data[:19], data[19:]
    assert sum(H) == systems and sum(H[12:]) == wide == hits == 0
    assert sum(u*3**c for c,u in enumerate(H)) == full
    assert ns == sum(rk)*3**(k-1) + (a == 0)*(2*3**(k-1)-1)
    assert sum(rk) <= b-a and (key > 0) == (systems > 0)


def read_summary(source):
    summary = json.loads((where/'correlations.json').read_text())
    assert summary['input'] == digest(source.encode())
    jobs = list(batches())
    result = summary['records']
    assert len(result) == len(jobs) == len(set(jobs)) == 842
    for j,r in zip(jobs,result):
        validate(j,r)
    totals = [sum(v[i] for v in result) for i in range(6,13)]
    assert totals == [54190170513,54067717265,200526453,202323173,192018798,0,0]
    print('Range totals', totals, flush=True)
    return dict(zip(jobs,result))


def control(t,src,profiles):
    """Fix two centers, choose offsets, and compare every one of the 333 signs."""
    a = profiles[t//2]
    orbit = trit_orbit()
    # R is indexed by residue modulo 3, then field coordinate.
    R = [[a[7*(3*(t%2)+i)+orbit[j]] for j in range(37)] for i in range(3)]
    cells = [(i, s*(1 << j) % 37) for i in range(3) for j in range(6)
             if abs(R[i][1 << j]) == 1 for s in (1,-1)]
    if t%2:
        cells.append((2,0))
    rng = Random(37009+t)
    for attempt in range(1000):
        pos = [[0]*37 for _ in range(3)]
        code = 0
        for e,(i,j) in enumerate(cells):
            r = rng.randrange(3)
            code += 3**e*r
            for h in [1,10,26]:
                pos[i][j*h % 37] = r
        x = []
        for i in range(333):
            m = R[i%3][i%37]
            x.append(m//3 if abs(m) == 3 else m*(-1 if i//3%3 == pos[i%3][i%37] else 1))
        if sum(sum(x[i::9])**2 for i in range(9)) <= 585:
            break
    else:
        raise AssertionError(t)
    assert sum(x) == 1 and all(x[s] == x[10*s % 333] for s in range(333))
    corr = [sum(x[i]*x[(i+s)%333] for i in range(333)) for s in range(333)]
    assert all(corr[s] == corr[10*s%333] for s in range(333))
    for exe in ['correlations','check_correlations']:
        words = run(exe,t,0,1,'control',code,data=src).split()
        assert words[:4] == ['hit',str(t),'0','0']
        masks = list(map(int,words[4:]))
        assert len(masks) == 9 and all(0 <= v < 2**37 for v in masks)
        assert x == [1-2*((masks[i%9] >> (i%37)) & 1) for i in range(333)]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument('--full',action='store_true')
    g.add_argument('--jobs',type=int,nargs='+',help='zero-based range numbers')
    g.add_argument('--control',action='store_true',help='18 sign words with multiplier 10')
    g.add_argument('--audit',action='store_true',help='check inputs and arithmetic only')
    p.add_argument('--workers',type=int,default=1)
    opt = p.parse_args()
    src = run('classify')
    profiles = check_input(src)
    results = read_summary(src)
    for v in results.values():
        t = v[0]
        block = profiles[t//2][21*(t%2):21*(1+t%2)]
        assert 2*sum(abs(x)==1 and i%7 != 6 for i,x in enumerate(block)) == v[3]
    if opt.audit:
        return
    if opt.control:
        for t in range(18):
            control(t,src,profiles)
        print('Confirmed 18 positive controls in both programs')
        return
    jobs = list(results)
    if opt.jobs:
        assert all(0 <= i < len(jobs) for i in opt.jobs) and len(set(opt.jobs)) == len(opt.jobs)
        jobs = [jobs[i] for i in opt.jobs]
    elif not opt.full:
        jobs = pre
    def replay(j):
        for exe in ['correlations','check_correlations']:
            raw = run(exe,*j,data=src)
            lines = raw.splitlines()
            marker = 'done ' if exe == 'correlations' else 'report '
            assert len(lines) == 1 and lines[0].startswith(marker), raw
            counts = list(map(int,lines[0].split()[1:]))
            validate(j,counts)
            assert counts == results[j], (j,exe,counts)
        return j
    with ThreadPoolExecutor(opt.workers) as pool:
        for i,key in enumerate(pool.map(replay,jobs)):
            print(i+1, 'of', len(jobs), 'matched', key, flush=True)


if __name__ == '__main__':
    main()
