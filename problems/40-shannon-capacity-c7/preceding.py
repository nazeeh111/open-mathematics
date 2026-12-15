"""Recover earlier witnesses from shared physical inputs and compare exact counts."""
import argparse
from hashlib import sha256
import gzip
import json
from pathlib import Path

from verify import DATA, Grammar, check, read, book_counts, factor, verify_links
from math import prod

ORIGINAL = (*map(str,range(3,10)), '3,alt', '4,alt')
LINKS = [['3','3,alt'],['4','4,alt']]


def subset(doc):
    # The ordering is that of the archived whole-component JSON payload.
    return dict(books={k:doc['books'][k] for k in ORIGINAL},factors=doc['factors'][:7721],
                switches=doc['switches'])


def pack(payload):
    return json.dumps(payload,separators=(',',':')).encode()


def replay(doc, sides, stage):
    """Reassemble a previous certificate. All geometric inputs occur in doc."""
    filename={'whole':'preceding.json','earlier':'earlier.json.gz',
              'placement':'placement.json.gz'}[stage]
    base = read(DATA/filename)
    payload = subset(doc)
    profiles = {k:sides[k] for k in ('2',*ORIGINAL)}
    if stage=='whole':
        payload.update({k:base[k] for k in ('variants','M','lower')})
        check(sum(map(len,base['variants'].values()))==112, 'earlier address count')
        check(base['sha256']=='c2f14e28630143e27b77d7c61fa2487ace57f971c86c8df2e489ebffc10b4861',
              'b33fc71 digest')
    else:
        check(doc['links'][:2]==LINKS, 'original directions')
        payload.update(variants=doc['variants'])
        if stage=='earlier':
            payload.update(M=base['M'],lower=base['lower'])
            check(len(base['copies'])==25, 'intermediate copy count')
        else:
            check(len(base['copies'])==32, 'placement copy count')
            check(base['links']==LINKS and base['switches']==doc['switches'] and
                  base['variants']==doc['variants'], 'placement data')
            check(json.loads(json.dumps(profiles))==base['side_counts'],'placement profiles')
        payload.update(links=LINKS,copies=base['copies'],M=base['M'],lower=base['lower'])
    check(sha256(pack(payload)).hexdigest()==base['sha256'],stage+' payload drift')
    g = Grammar(profiles,payload['switches'],payload['variants'],
                payload.get('links',[]),payload.get('copies',[]))
    m = int(base['M'])
    check(base['dimension']==700 and g.mass==m,stage+' mass')
    q = int(base['lower'].replace('.',''))
    check(q**700 < m*10**21000 < (q+1)**700,stage+' bracket')
    check(int(doc['M'])**700>m**700>int(read(DATA/'first.json')['M'])**700,
          stage+' cross powers')
    return payload


def initial(doc,sides):
    """Recover the first cut at width five, including the old factor numbering."""
    info = read(DATA/'initial39.json.gz')
    order = list(range(len(doc['factors'])))
    for old,new in info['factor_moves']:
        order[old]=new
    check(sorted(order)==list(range(len(order))), 'factor renaming')
    inv={x:i for i,x in enumerate(order)}
    payload=doc.copy()
    payload['factors']=[doc['factors'][i] for i in order]
    books={k:[[inv[z] for z in r] for r in rows] for k,rows in doc['books'].items()}
    books['5,alt']=info['book']
    payload.update(books=books,M=info['M'],lower=info['lower'])
    check(sha256(pack(payload)).hexdigest()==info['sha256']==
          '70eb5a1aecb84d0d56132df3393df53a8921942c74d02c8e65414497e68a4849',
          'first 39-version witness')
    # All other books are unchanged up to factor numbering.
    fs=[factor(f) for f in payload['factors']]
    counts=book_counts(fs,books['5,alt'],5)
    check(list(counts)==info['counts'], 'earlier width-five count')
    verify_links(fs,books,[['5','5,alt']])
    g=Grammar({**sides,'5,alt':counts},doc['switches'],doc['variants'],doc['links'],doc['copies'])
    v=int(info['lower'].replace('.',''))
    check(info['dimension']==700 and g.mass==int(info['M']) and
          v**700 < g.mass*10**21000 < (v+1)**700, 'earlier 39-version rate')
    check(int(doc['M'])**700 > g.mass**700 > int(read(DATA/'placement.json.gz')['M'])**700,
          'earlier 39-version cross powers')
    # Back-propagate multiplicities in the expression to recover the cut price.
    coefficient=[0]*len(g.rows)
    coefficient[g.root]=1
    for i in reversed(range(len(g.rows))):
        if coefficient[i] and g.rows[i]:
            for row in g.rows[i]:
                term=coefficient[i]*prod(g.weights[j] for j in row)
                for j in row:
                    if g.weights[j]:
                        coefficient[j]+=term//g.weights[j]
    a,b=(coefficient[g.intern[role,'5,alt']] for role in ('inside','outside'))
    check(b>a>0 and (2*15575061-1)*(b-a)<2*10**6*a<(2*15575061+1)*(b-a),
          'marginal cut price')
    return payload


def preceding(doc,sides):
    return int(replay(doc,sides,'whole')['M'])


def earlier(doc,sides):
    return int(replay(doc,sides,'earlier')['M'])


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path,help='write the four reconstituted JSON witnesses')
    args = parser.parse_args()
    doc = read(DATA/'code.json.gz')
    profiles = read(DATA/'verified.json')['side_counts']
    previous = 0
    for label in ('whole','earlier','placement','initial39'):
        code = initial(doc,profiles) if label=='initial39' else replay(doc,profiles,label)
        check(int(code['M'])**700>previous**700,'stage order')
        previous = int(code['M'])
        if args.export:
            args.export.mkdir(parents=True,exist_ok=True)
            (args.export/(label+'.json.gz')).write_bytes(gzip.compress(pack(code),mtime=0))
        print('PASS',label,code['lower'])
