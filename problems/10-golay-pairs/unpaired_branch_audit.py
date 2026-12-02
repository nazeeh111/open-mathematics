"""Verify the union of two-dimensional proof regions with proven prefix obstructions."""
import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path
from tap_guard_verify import verify_row
from tap_guard_coverage import coverage
from tap_prefix_sat import CASES,cadical
from global_filters import divide, primitive

def read(path):
    with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as stream:
        return [json.loads(line) for line in stream if line.strip()]

def run(paths,solver,left,magnitude):
    cases=[c for c in CASES if c[0]==left and abs(c[2])==magnitude]
    regions={c:[] for c in cases}
    checked=0
    for path in paths:
        for record in read(path):
            if not any(tuple(v) in regions for v in record['orbit']):continue
            members,guards=verify_row(record,solver)
            checked+=1
            for c in members:
                if c in regions:regions[c].append(guards)
    # These half-plane and boundary obstructions are proved in unpaired-left.md.
    if left and magnitude==2:
        analytic=[(((1,2,-1),-1),),(((1,2,-1),0),)]
    elif left:
        analytic=[(((1,2,-1),s),((-2,1,0),1)) for s in (-1,0)]
    else:analytic=[]
    memo={}
    summary=[]
    for case in cases:
        # At this single spacing the two filters have an exact inflated quartic.
        # The quartic descent is independent of this guard-coverage argument.
        special = []
        if case in ((True,-2,-1,3),(True,2,-1,2)):
            _,c,h,root = case
            w = (1,0,0,c%5,(2*h)%5,0,0,0,0,root)
            reduced, anti = primitive(w,5)
            target = (1,2,0,4,2) if root==3 else (1,3,0,1,2)
            assert reduced == target
            cofactor, rem = divide(w,reduced,5)
            assert not rem and len(cofactor)==6
            assert tuple(x*(4 if anti else 1)%5 for x in cofactor)==tuple(reversed(cofactor))
            special = [(((3,0,-1),0),((0,9,-4),0))]
        key=tuple(regions[case])+tuple(special)
        if key not in memo:memo[key]=coverage([*key,*analytic])
        info=memo[key]
        summary.append(dict(case=case,complete=info['complete'],fraction=info['fraction'],witness=info['witness'],**({'quartic_spacing':[3,4,9]} if special else {})))
    return dict(records_checked=checked,results=summary)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('side',choices=['left','right'])
    cli.add_argument('magnitude',type=int,choices=(1,2))
    cli.add_argument('files',nargs='+',type=Path)
    cli.add_argument('--solver',type=Path)
    a=cli.parse_args()
    if not __debug__:raise ValueError('run with assertions enabled')
    print(json.dumps(run(a.files,a.solver or cadical(),a.side=='left',a.magnitude),default=str,sort_keys=True))
