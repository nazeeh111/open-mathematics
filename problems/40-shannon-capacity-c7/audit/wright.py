"""Independent replay of the two numerical witnesses in Wright's archive."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from verify import DATA, factor, verify, check, ten_words, read
from replay import DONOR, compress

NAME='wright/research/shannon-capacity-c7/2026-12-15/NIGHTFALL_9a_C7_lower_replay.zip'
NEW=[[5,2,292,2,3,2,5],[5,3,309,5,6,2,3]]


def replay(root,where):
    archive=root/NAME
    check(sha256(archive.read_bytes()).hexdigest()==read(HERE.parent/'sources.json')[NAME],
          'replay bundle digest')
    with ZipFile(archive) as pack:
        for f in ('bpz_seed.json','rectangles.json.gz','exchanges.txt','rules.json'):
            check(pack.read('upstream/data/'+f)==(DATA/f).read_bytes(),'base data '+f)
        bodies=[pack.read(path) for path in ('parent.json','certificate.json')]
    parent,new=map(json.loads,bodies)
    claim=read(DATA/'reported-kawane.json')
    check(sha256(bodies[0]).hexdigest()==claim['certificate_sha256']==new['parent_sha256'],
          'Kawane parent')
    check((parent['M'],parent['root'])==(claim['M'],claim['lower']),'archived parent count')
    check(new['factors']==parent['factors'] and len(new['factors'])==316,'factor bank')
    check(new['rows']=={**parent['rows'],'7':parent['rows']['7']+NEW},'exact patch')
    where.mkdir(exist_ok=True,parents=True)
    ten=ten_words()
    prior=read(DATA/'replays.json')
    previous=int(prior['x002']['M'])
    out={}
    for key,raw,body in zip(('kawane','wright'),(parent,new),bodies,strict=True):
        check(raw['dimension']==700 and len(DONOR)==8,'input format')
        factors=list(DONOR)+[factor(t) for t in raw['factors']]
        code=dict(factors=factors,books=raw['rows'],M=raw['M'],lower=raw['root'])
        result=verify(factors,code['books'],ten,code['M'],code['lower'])
        counts={k:tuple(map(int,v)) for k,v in raw['sideCounts'].items()}
        check(all(tuple(result['side_counts'][k])==v for k,v in counts.items()) and
              result['side_counts'].keys()==counts.keys(),'all auxiliary counts')
        result['input']=NAME
        result['sha256']=sha256(body).hexdigest()
        check(result['dimension']==700 and previous**700<int(result['M'])**700
              <int(prior['ahmed']['M'])**700,'order')
        previous=int(result['M'])
        compress(where/(key+'.json.gz'),code)
        (where/(key+'.report.json')).write_text(json.dumps(result,indent=2)+'\n')
        out[key]=result
        print(key,result['lower'],result['side_pairs'],'side pairs',flush=True)
    j,q=out['kawane']['side_counts']['7']
    check(tuple(out['wright']['side_counts']['7'])==(j+31141760,q),'width seven change')
    text=json.dumps(out,indent=2)+'\n'
    (where/'wright-results.json').write_text(text)
    if (DATA/'wright.json').exists():
        check(text==(DATA/'wright.json').read_text(),'published replay data')
    print('PASS both exact counts and the two extra products')


if __name__=='__main__':
    replay(Path(sys.argv[1]),Path(sys.argv[2]))
