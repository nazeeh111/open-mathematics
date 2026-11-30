"""One-saddle ribbon disks on the level Reidemeister component, all framings."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import sys

import regina
from spherogram import Link
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "bands"))
from search import band_paths

def regina_link(link):
    return regina.Link.fromPD(link.PD_code(min_strand_index=1))

def zero_linking_bands(source, max_core):
    normalize_crossing_labels(source)
    for path in band_paths(source, max_core):
        if path[-1].strand_label() in {s.strand_label() for s in path[1:-1]}:
            continue
        start,end=path[0],path[-1]
        parity=int((start==start.oriented())==(end==end.oriented()))
        coords=[(s.crossing.label,s.strand_index) for s in path]
        for under in product((False,True),repeat=len(path)-2):
            def target(index):
                link=add_one_band(source,Band(coords,under,parity+2*index))
                assert len(link.link_components)+link.unlinked_unknot_components==2
                return link
            def linking(link):
                n=link.linking_number()
                assert n==int(n)
                return abs(int(n))
            zero,one=target(0),target(1)
            a,b=linking(zero),linking(one)
            offset,={v for v in (a,-a) if abs(v+1)==b}
            t=-offset
            candidate=zero if t==0 else one if t==1 else target(t)
            assert linking(candidate)==0
            yield coords,under,parity+2*t,candidate


def search(source, max_core):
    counts = Counter()
    unlink = regina.Link(2).jones()
    for coords,under,twist,candidate in zero_linking_bands(source,max_core):
        counts["families"]+=1
        if not candidate.crossings:
            raise RuntimeError(('crossing-free target',coords,under,twist))
        link=regina_link(candidate)
        extra=candidate.unlinked_unknot_components
        assert link.countComponents()+extra==2
        polynomial=link.jones()
        if extra:
            polynomial=polynomial*unlink
        if polynomial==unlink:
            counts['unlink_jones']+=1
            link.simplify()
            if not link.size():
                counts['certified_unlink']+=1
                print('witness',source.PD_code(),coords,under,twist,flush=True)
    return counts

def main():
    control=search(Link('6_1'),0)
    assert control['certified_unlink']>0
    print('stevedore',dict(control),flush=True)
    source=regina_link(Link(json.loads((ROOT/'census/19nh_000055346.json').read_text())))
    visited=set()
    def visit(sig,diagram):
        key=diagram.sig()
        if key not in visited:
            visited.add(key)
            link=Link([tuple(i-1 for i in row) for row in regina.Link.fromSig(key).pdData()])
            print(key,dict(search(link,1)),flush=True)
        return False
    assert not source.rewrite(0,1,visit)
    print('level signatures',len(visited))

if __name__=='__main__':
    main()
