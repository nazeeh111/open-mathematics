"""Recover earlier witnesses from shared physical inputs and compare exact counts."""
import argparse
from hashlib import sha256
import gzip
import json
from pathlib import Path

from verify import DATA, Grammar, check, read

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


def preceding(doc,sides):
    return int(replay(doc,sides,'whole')['M'])


def earlier(doc,sides):
    return int(replay(doc,sides,'earlier')['M'])


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path,help='write the three reconstituted JSON witnesses')
    args = parser.parse_args()
    doc = read(DATA/'code.json.gz')
    profiles = read(DATA/'verified.json')['side_counts']
    previous = 0
    for label in ('whole','earlier','placement'):
        code = replay(doc,profiles,label)
        check(int(code['M'])**700>previous**700,'stage order')
        previous = int(code['M'])
        if args.export:
            args.export.mkdir(parents=True,exist_ok=True)
            (args.export/(label+'.json.gz')).write_bytes(gzip.compress(pack(code),mtime=0))
        print('PASS',label,code['lower'])
