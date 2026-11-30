"""Identify the component knots and compare the surviving link diagrams."""
from pathlib import Path
import json
import regina
from spherogram import Link

HERE=Path(__file__).resolve().parent
EXCEPTION='uabcdefghijbckglmnoplqruadsfqreskhptnjiotmRQwfzjl3Y1ssBg'
COMMON='mabcdeafghcbigjkldejklhiflnLvNzoN'

def survivors():
    return {r['sig'] for r in map(json.loads,(HERE/'covering-results.jsonl').read_text().splitlines())
            if not r['obstructed'] and r['sig']!=EXCEPTION}

def main():
    regina.RandomEngine.reseedWithDefault()
    keys=survivors()
    assert len(keys)==20
    component_diagrams=set()
    for key in sorted(keys):
        src=Link(regina.Link.fromSig(key).pdData())
        positive=[]
        for i in range(2):
            sub=src.sublink(i)
            if sub.crossings:
                r=regina.Link.fromPD(sub.PD_code(min_strand_index=1))
                r.simplifyToLocalMinimum()
                if r.size():
                    positive.append(r.sig())
        assert len(positive)==1
        component_diagrams.add(positive[0])
    for s in component_diagrams:
        r=regina.Link.fromSig(s)
        for h in [0,1]:
            while r.size()>11 and r.simplifyExhaustive(h,1):
                pass
        assert r.sig()==COMMON
    common=regina.Link.fromSig(COMMON)
    assert common.simplifyExhaustive(2,1) and common.size()==11
    target=regina.Link.fromPD(Link('K11n42').PD_code(min_strand_index=1)).sig()
    assert common.rewrite(2,1,lambda s,l:l.size()==11 and l.sig()==target)
    assert len(component_diagrams)==17
    print(f'{len(keys)} links; {len(component_diagrams)} component diagrams')
    print('Each has components the unknot and Kinoshita–Terasaka, up to mirror.')

if __name__=='__main__':
    main()
