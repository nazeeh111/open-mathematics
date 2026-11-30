"""Test the component knots of Alexander-rank survivors for smooth caps."""
from collections import Counter
from pathlib import Path
import json
import random
import snappy
from level_framings import Link,regina_link
from search import alexander_data,fox_milnor_possible,goeritz


def component_result(knot, cache):
    knot.simplify('basic')
    if not knot.crossings:
        return 'unknot'
    sig=regina_link(knot).sig()
    if sig in cache:
        return cache[sig]
    if not fox_milnor_possible(alexander_data(knot)):
        status='Fox-Milnor'
    else:
        m,correction=goeritz(knot)
        a,b=map(int,m.qfsign())
        if a-b+correction:
            status='signature'
        else:
            floer=knot.knot_floer_homology()
            if floer['tau'] or floer['epsilon']:
                status='Floer'
            else:
                census=snappy.RibbonLinks.identify(knot.exterior(),extends_to_link=True)
                status='ribbon candidate '+census.name() if census else 'undecided'
    cache[sig]=status
    return status


def main():
    cache={}
    totals=Counter()
    survivors=[]
    random.seed(19)
    records=Path(__file__).with_name('split-results.jsonl')
    for line in records.read_text().splitlines():
        r=json.loads(line)
        if 'counts' in r:
            continue
        link=Link(r['pd'])
        hits=[component_result(link.sublink(i),cache) for i in range(2)]
        if any(x in ('Fox-Milnor','signature','Floer') for x in hits):
            totals['component obstruction']+=1
            continue
        simplified=regina_link(link)
        simplified.simplify()
        split=simplified.countDiagramComponents()==2
        totals['pass']+=1
        totals['visible split']+=int(split)
        survivors.append(dict(key=r['key'],coords=r['coords'],under=r['under'],
                              twist=r['twist'],components=hits,split=split,
                              simplified_signature=simplified.sig()))
    for row in survivors:
        print(json.dumps(row))
    print(json.dumps(dict(counts=totals)))

if __name__=='__main__':
    main()
