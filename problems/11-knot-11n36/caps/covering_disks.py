"""Test the orders of iterated covering-knot branched-cover homologies."""
from collections import Counter
from math import isqrt,prod
from pathlib import Path
import json
import regina
import snappy


def orders(link):
    orbifold=link.exterior()
    assert orbifold.num_cusps()==2
    # Mark both meridians with cone order 2 so each inherited filling slope
    # is explicit. In each three-cusp cover only one component has branched.
    orbifold.dehn_fill([(2,0),(2,0)])
    result=[]
    for first in orbifold.covers(2,cover_type='cyclic'):
        if first.num_cusps()!=3:
            continue
        fill=list(first.cusp_info('filling'))
        assert fill.count((1,0))==1 and fill.count((2,0))==2
        # The deck map interchanges the two lifts. Keep just one as a knot.
        first.dehn_fill((1,0),fill.index((2,0)))
        second,=first.covers(2,cover_type='cyclic')
        assert all(s==(1,0) for s in second.cusp_info('filling'))
        h=second.homology()
        assert h.betti_number()==0
        result.append(prod(map(int,h.elementary_divisors())))
    assert len(result)==2
    return sorted(result)


def main():
    assert orders(snappy.Link(braid_closure=[1,-1]))==[1,1]
    rows=[json.loads(l) for l in Path(__file__).with_name('component-results.jsonl').read_text().splitlines()]
    sigs=Counter(r['simplified_signature'] for r in rows if 'simplified_signature' in r)
    for sig,count in sorted(sigs.items()):
        knot=regina.Link.fromSig(sig)
        assert knot.countComponents()==2 and knot.countTrivialComponents()==0
        values=orders(snappy.Link(knot.pdData()))
        print(json.dumps(dict(sig=sig,multiplicity=count,orders=values,
                              obstructed=any(isqrt(v)**2!=v for v in values))),flush=True)

if __name__=='__main__':
    main()
