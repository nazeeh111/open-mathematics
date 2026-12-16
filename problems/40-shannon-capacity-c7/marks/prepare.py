
"""Normalize the 300-coordinate inputs into one explicit finite grammar.

All programs that verify the new bound can then run offline. Upstream
functions are neither imported nor invoked.
"""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
import raw
from geometry import Grammar,form,certify,decode
from raw import check

HERE=Path(__file__).resolve().parent


def pack(path):
    layout,items,base,tables=raw.read_inputs(path)
    fs,books=raw.decode(items,base)
    parts=raw.physical_books(fs,books)
    g=Grammar(parts)
    g.construct(layout['nodes'])
    entries=form(g,layout)
    check([len(g.nodes),sum(map(len,entries))]==[56,6329],'source template counts')
    certify(g,layout,entries)
    groups=[]
    for group in layout['blocks']:
        lines=[]
        for idx in group:
            for item in entries[idx]:
                orig=decode(item,False)[0]
                alt,tags=decode(item,True)
                lines.append([orig,alt,[s for s,k,r in tags]])
        groups.append(lines)
    names=tables['LETTERS']
    # Give the base sets by their point-set indices, including both
    # two-term unions. Write each binary rule as an array of products.
    factors={k:[n] for k,n in zip(names[:-2],tables['INDICES'],strict=True)}
    factors['X']=factors['W']+factors['D']
    factors['Y']=factors['Z']+factors['A']
    aux=dict(atoms=factors,
             flip=dict(zip(names,tables['FLIP'],strict=True)),
             binary={t:rule.split() for t,rule in tables['RULE'].items()},
             rowsets=tables['WORDS'])
    params={k:layout[k] for k in ('rows','denominator','prices','left','right')}
    return dict(factors=fs,side=books,grammar=g.ops,blocks=groups,auxiliary=aux,scheme=params)


def encode(doc):
    return (json.dumps(doc,separators=(',',':'),sort_keys=True)+'\n').encode()


if __name__=='__main__':
    out=encode(pack(Path(sys.argv[1])))
    where=HERE/'ingredients.json.gz'
    if where.exists():
        check(gzip.decompress(where.read_bytes())==out,'normalized data drift')
    else:
        with where.open('xb') as s:s.write(gzip.compress(out,mtime=0))
    print('normalized input SHA-256',sha256(out).hexdigest())
