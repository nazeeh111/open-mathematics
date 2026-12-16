"""Replay the v1.0.0 DRAT checks independently of the archived logs.

Input is an extracted release overlaid on the corresponding git tag.
Build the pinned checker first. See verification.md for exact details.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess

MANIFEST='d41ad3bba333d82cc48dd8dbc3f89a8d8c4ef99e32f580d964e14a435625638d'
PINS='ac137b2ebbea47c1f45d465b0f8cd95d124eca414a88f37b6892914214a91e2e'
SOURCE='d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee'
TRIVIAL={11,15,19,23,24,28}
TRACES={13,14,20,21,22}


def require(ok,where):
    if not ok:
        raise ValueError(where)


def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda:f.read(1024*1024),b''):
            h.update(chunk)
    return h.hexdigest()


def load(path,digest):
    require(sha(path)==digest,path)
    return json.loads(path.read_text())


def inputs(root):
    m=load(root/'manifest.json',MANIFEST)
    pin=load(root/'dependency_pins.json',PINS)
    for info in pin['files']:
        name=root/info['path']
        require(name.stat().st_size==info['bytes'] and sha(name)==info['sha256'],name)
    checker=root/'tools/drat-trim/drat-trim'
    require(sha(checker.with_suffix('.c'))==m['tools']['drat_trim_source_sha256']==SOURCE,
            'checker source')
    rec={r['subgroup_id']:r for r in m['records']}
    require(len(m['records'])==11 and set(rec)==TRIVIAL|TRACES,'IDs')
    return checker,rec


def replay(root,cache):
    checker,rec=inputs(root.resolve())
    cache=cache.resolve()
    cache.mkdir(parents=True,exist_ok=True)
    bad=cache/'bad.drat'
    bad.write_bytes(b'0\n')
    results=[]
    # Keep raw checker output in the local cache. Never use supplied logs.
    for i in (13,0,11,14,15,19,20,22,23,24,28,21):
        record=rec[i or 13]
        cnf,proof=(root.resolve()/record[k] for k in ('proof_cnf','proof'))
        for k,p in (('proof_cnf',cnf),('proof',proof)):
            if not i and k=='proof':
                continue
            require(p.stat().st_size==record[k+'_bytes'] and sha(p)==record[k+'_sha256'],p)
        if not i:
            proof=bad
        log=cache/f'{i}.log'
        marker=cache/f'{i}.json'
        key=[sha(checker),MANIFEST,i,sha(Path(__file__))]
        prior=json.loads(marker.read_text()) if marker.exists() else {}
        if prior.get('key')==key and log.exists() and prior.get('sha')==sha(log):
            code=prior['code']
        else:
            print('checking',i or 'negative control for 13',flush=True)
            tmp=log.with_suffix('.tmp')
            with tmp.open('wb') as out:
                code=subprocess.run([checker,cnf,proof,'-I'],stdout=out,
                                    stderr=subprocess.STDOUT).returncode
            tmp.replace(log)
        lines=[line.strip() for line in log.read_bytes().splitlines()]
        ok=lines.count(b's VERIFIED')
        no=lines.count(b's NOT VERIFIED')
        early=any(b'c trivial UNSAT' in line for line in lines)
        if i==0:
            require(code>0 and ok==0 and no==1 and not early,'bogus proof')
            label='rejected'
        elif i in TRIVIAL:
            require((code,ok,no,early)==(1,1,0,True),i)
            label='trivial'
        else:
            require((code,ok,no,early)==(0,1,0,False),i)
            label='trace'
        tmp=marker.with_suffix('.writing')
        tmp.write_text(json.dumps(dict(key=key,sha=sha(log),code=code)))
        tmp.replace(marker)
        result=f"{i or 'bogus13'} {cnf.stat().st_size} {proof.stat().st_size} {code} {ok} {no} {label}"
        results.append(result)
        print(result,flush=True)
    return '\n'.join(results)+'\n'


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('phase',type=Path,help='path to lp333/proof_phase2')
    p.add_argument('cache',type=Path)
    args=p.parse_args()
    results=replay(args.phase,args.cache)
    (args.cache/'results.txt').write_text(results)
    expected=Path(__file__).resolve().parent.parent/'evidence'/'drat.txt'
    if expected.is_file():
        require(results==expected.read_text(),'transcript')
