"""Search a two-saddle ribbon disk for the identified 19-crossing target."""
import json
from collections import Counter
from pathlib import Path
import random
import sys

import regina
from spherogram import Link
from spherogram.links.bands.core import Band, add_one_band, min_len_bands, normalize_crossing_labels

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'bands'))
from search import goeritz


def oriented(link, crossed):
    normalize_crossing_labels(link)
    return min_len_bands(link,max_twists=3,max_band_len=2+crossed)


def connected_projection(link):
    if not link.crossings:
        return False
    seen=set()
    todo=[link.crossings[0]]
    while todo:
        crossing=todo.pop()
        if crossing not in seen:
            seen.add(crossing)
            todo.extend(adj for adj,port in crossing.adjacent if adj not in seen)
    return len(seen)==len(link.crossings)


def run(source, max_first=2, max_second=1):
    stats=Counter()
    for band in oriented(source,max_first):
        intermediate=add_one_band(source,band)
        stats['first']+=1
        if intermediate.linking_number()!=0:
            continue
        stats['first_linking_zero']+=1
        if (not intermediate.unlinked_unknot_components and connected_projection(intermediate)
                and int(goeritz(intermediate)[0].matdet())):
            continue
        stats['first_zero_determinant']+=1
        intermediate.simplify('level',type_III_limit=60)
        if not intermediate.crossings:
            assert intermediate.unlinked_unknot_components==2
            return stats,[band.compressed_spec()]
        prior=intermediate.unlinked_unknot_components
        intermediate.unlinked_unknot_components=0
        pre=intermediate.PD_code()
        for second in oriented(intermediate,max_second):
            final=add_one_band(intermediate,second)
            stats['second']+=1
            links=Counter()
            for crossing in final.crossings:
                a,b=crossing.strand_components[0],crossing.strand_components[1]
                if a!=b:
                    links[min(a,b),max(a,b)]+=crossing.sign
            if any(links.values()):
                continue
            stats["second_pairwise_linking_zero"]+=1
            if not final.crossings:
                assert prior + final.unlinked_unknot_components == 3
                return stats,[band.compressed_spec(),pre,second.compressed_spec()]
            r=regina.Link.fromPD(final.PD_code(min_strand_index=1))
            r.simplify()
            if r.size()==0 and r.countComponents()+prior+final.unlinked_unknot_components==3:
                return stats,[band.compressed_spec(),pre,second.compressed_spec()]
    return stats,None


if __name__=='__main__':
    random.seed(11036)
    control=Link('6_1')
    counts,hit=run(control.connected_sum(control),max_first=0,max_second=1)
    assert hit and len(hit)==3
    print('double-stevedore',dict(counts),hit,flush=True)
    for label,source in [('stevedore',Link('6_1')),('19nh_000055346',
            Link(json.loads((ROOT/'census/19nh_000055346.json').read_text())))]:
        counts,hit=run(source)
        print(label,dict(counts),hit,flush=True)
        if label=='stevedore':
            assert hit
