"""Validate both multiplier-10 character-margin ledgers and every terminal sign pair."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

import check_pair
import character_lags as lags
from paley_inputs import E,DIGEST,inputs
import paley_search as search

if not __debug__:
    raise SystemExit("Enable assertions.")


def read(path=E/'paley-ten.json'):
    data=json.loads(Path(path).read_bytes())
    assert data['inputs']==DIGEST[0]
    return data['jobs']


def verify(path=E/'paley-ten.json',direct=False):
    plans=inputs(False)
    import paley_weight
    paley_weight.verify(plans)
    templates,jobs=plans
    records=read(path)
    assert len(records)==len(jobs)==3843
    counts=Counter()
    report=[]
    totals=[0]*7
    by_m={}
    best=[]
    for j,row in enumerate(records):
        info=search.verify_ten(j,plans,row)
        n=templates[jobs[j][0]][3]
        for a in (totals,by_m.setdefault(n,[0]*7)):
            for i,x in enumerate(info):a[i]+=x
        hits=[r for r in row[-1] if r.startswith('hit ')]
        pairs=list(lags.ten_pairs(j,plans,hits)) if hits else []
        bins,scores,h=lags.audit(pairs)
        report.append([j,bins,scores,h])
        assert dict(bins).get(0,0)==info[-2]
        assert sum(x for d,x in bins if d)==info[-1]
        counts.update(dict(bins))
        if scores[0]:best.append([scores[0][:2],j,scores[0][2]])
        if direct:
            for p,q,d,y in pairs:
                c=check_pair.all_lags(lags.signs(p),lags.signs(q))
                assert c==lags.correlation(p,q)
                assert any(r!=-2 for r in c[1:])
    for n,v in sorted(by_m.items()):print('variables',n,v)
    print('Multiplier 10, character margins',totals)
    print('First failing lag, with zero denoting all modular matches',sorted(counts.items()))
    print('Minimum number of failed lags, then energy, list and hit',min(best))
    digest=sha256(search.pack(report)).hexdigest()
    print('Independent lag records',digest)
    assert totals==[3843,5837,4807902413393,262312728,406378442,416,74]
    return totals,digest


def replay(cache):
    search.search(cache,False,expected=read())


if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser(description=__doc__)
    p.add_argument('--direct',action='store_true',help='also use 332 explicit dot products at every match')
    p.add_argument('--file',type=Path,default=E/'paley-ten.json')
    args=p.parse_args()
    verify(args.file,args.direct)
