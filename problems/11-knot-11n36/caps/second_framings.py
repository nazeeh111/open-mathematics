"""Test all face bands with arbitrary framing on retained two-component diagrams."""
from collections import Counter
import json
from pathlib import Path
import regina
from level_framings import (Link, Band, add_one_band, band_paths,
                            normalize_crossing_labels, regina_link)

def component(s):
    return s.crossing.strand_components[s.strand_index]

def linking_entries(link):
    sums=Counter()
    for c in link.crossings:
        a,b=c.strand_components[0],c.strand_components[1]
        if a!=b:
            sums[min(a,b),max(a,b)]+=c.sign
    assert all(v%2==0 for v in sums.values())
    return {pair:v//2 for pair,v in sums.items()}

def search(sig):
    r=regina.Link.fromSig(sig)
    assert r.countComponents()==2 and r.countTrivialComponents()==0
    src=Link([tuple(x-1 for x in row) for row in r.pdData()])
    normalize_crossing_labels(src)
    unlinks=[regina.Link(n).jones() for n in (1,2,3)]
    counts=Counter()
    for start,end in band_paths(src,0):
        cut=component(start)
        if cut!=component(end):
            continue
        coords=[(s.crossing.label,s.strand_index) for s in (start,end)]
        parity=int((start==start.oriented())==(end==end.oriented()))
        mark=src.link_components[1-cut][0]
        def values(n):
            l=add_one_band(src,Band(coords,[],parity+2*n))
            assert len(l.link_components)+l.unlinked_unknot_components==3
            other=l.crossings[mark.crossing.label].strand_components[mark.strand_index]
            pair=tuple(i for i in range(3) if i!=other)
            lk=linking_entries(l)
            fixed=sorted(abs(v) for k,v in lk.items() if other in k and v)
            return l,abs(lk.get(pair,0)),fixed
        counts['families']+=1
        zero,a,fixed=values(0)
        if fixed:continue
        one,b,check=values(1)
        assert not check
        offset,={k for k in (a,-a) if abs(k+1)==b}
        n=-offset
        if n==0:l=zero
        elif n==1:l=one
        else:l,_,_=values(n)
        assert not any(linking_entries(l).values())
        counts['pairwise_zero']+=1
        reduced=regina_link(l)
        jones=reduced.jones()
        for _ in range(l.unlinked_unknot_components):
            jones=jones*unlinks[1]
        if jones!=unlinks[2]:
            continue
        counts['unlink_polynomial']+=1
        original=l.PD_code()
        reduced.simplify()
        while reduced.size() and reduced.simplifyExhaustive(0,1):
            pass
        print(json.dumps(dict(sig=sig,coords=coords,twist=parity+2*n,pd=original,
                              crossings_left=reduced.size(),
                              components=reduced.countComponents()+l.unlinked_unknot_components)),
              flush=True)
    return counts

if __name__=='__main__':
    rows=[json.loads(l) for l in Path(__file__).with_name('component-results.jsonl').read_text().splitlines()]
    sigs=sorted({r['simplified_signature'] for r in rows if 'simplified_signature' in r})
    for sig in sigs:
        print(json.dumps(dict(sig=sig,counts=search(sig))),flush=True)
