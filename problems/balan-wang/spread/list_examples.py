"""Read, independently certify and optionally regenerate the fixed-list examples."""
import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from check_list import verify, passes, require

HERE = Path(__file__).resolve().parent/'examples'


def read(name):
    return json.loads((HERE/(name+'.json')).read_text())


def check_case(m, resolution, ratio, rebuild):
    job = read(f'cycle-{m}')
    n = 2*m-1
    require(job == {'n':n, 'm':m, 'blocks':[
        sorted((i+j)%n for j in range(m)) for i in range(n)]}, 'wrong intervals')
    sol = read(f'design-{m}-{resolution}')
    low, high = verify(job,sol,resolution)
    if rebuild:
        from lists import solve
        require(solve(job,resolution) == sol, 'regeneration differs')
    witness = read(f'unlisted-{m}-{resolution}')
    which = witness['block']
    require(type(which) is list and len(which)==m and which==sorted(set(which))
            and all(type(i) is int and 0 <= i < n for i in which)
            and which not in job['blocks'], 'not an omitted block')
    x,y,d = witness['interval']
    require(all(type(i) is int for i in (x,y,d)) and
            y==x+1 and x>0 and d==10**10, 'unlisted interval')
    a = sol['rows']
    cap = max(sum(t*t for t in r) for r in a)
    def stronger(b, t):
        return passes([a[i] for i in b],cap,Fraction(t,d))
    require(stronger(which,x) and not stronger(which,y), 'omitted score')
    if m==5:
        for b in combinations(range(n),m):
            require(stronger(b,x), 'global score')
    require(low > ratio*Fraction(y,d), 'ratio')
    print(m,'dimensions, resolution',resolution,'list interval',sol['interval'],
          'omitted interval',witness['interval'],'ratio >',ratio,flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--rebuild',action='store_true',help='regenerate all three arrays')
    opt = ap.parse_args()
    for case in ((5,0,4108),(5,4,134),(9,0,12891)):
        check_case(*case,opt.rebuild)
