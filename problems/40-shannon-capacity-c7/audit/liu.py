"""Replay Devin Liu's public length-700 data with the local verifier."""
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from verify import DATA, check, factor, read, ten_words, verify
from replay import DONOR, compress

NAME='liu/certificate.json'


def replay(source,out):
    b=(source/NAME).read_bytes()
    digest=sha256(b).hexdigest()
    check(digest==read(ROOT/'sources.json')[NAME],'Liu input digest')
    entry=json.loads(b)
    parent=read(DATA/'wright.json')['kawane']
    check(parent['sha256']==entry['parent_sha256'] and entry['baseline']==parent['M'],
          'parent count and digest')
    check(entry['dimension']==700 and entry['format']=='c7-variable-rectangles-700-v1',
          'input format')
    items=list(DONOR)+[factor(t) for t in entry['factors']]
    check(len(DONOR)==8 and len(items)==545,'factor bank size')
    code=dict(factors=items,books=entry['rows'],M=entry['M'],lower=entry['root'])
    report=verify(items,code['books'],ten_words(),code['M'],code['lower'])
    counts={s:tuple(map(int,v)) for s,v in entry['sideCounts'].items()}
    check({s:tuple(v) for s,v in report['side_counts'].items()}==counts,'side counts')
    old=read(DATA/'replays.json')
    m=int(report['M'])
    check(int(old['c20']['M'])**700<m**700<int(old['c21']['M'])**700,'cross powers')
    check(int(parent['M'])**700<m**700<int(read(DATA/'verified.json')['M'])**700,
          'parent and local powers')
    report['input']=NAME
    report['sha256']=digest
    out.mkdir(exist_ok=True,parents=True)
    compress(out/'liu.json.gz',code)
    body=json.dumps(report,indent=2)+'\n'
    (out/'liu.report.json').write_text(body)
    if (DATA/'liu.json').is_file():
        check(body==(DATA/'liu.json').read_text(),'published replay')
    print('PASS Liu',digest,report['lower'],report['side_pairs'],'side pairs',
          report['terminal_pairs'],'terminal pairs')


if __name__=='__main__':
    replay(Path(sys.argv[1]),Path(sys.argv[2]))
