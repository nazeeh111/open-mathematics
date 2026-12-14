"""Rebuild the proofs for the two finite obstructions, with pinned sources.

Run with Python 3.10 or later. A Lean executable for 4.19.0 is needed
unless --generate-only is given. Each proof file uses only Std. The
generated files carry all matrix literals and XOR witnesses.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
from tempfile import TemporaryDirectory

from certify import module
from even_certify import module as even_module

ROOT=Path(__file__).resolve().parent
RECEIPT=ROOT/'lean-sources.json'


def generate():
    sources={path.stem:path.read_bytes() for path in
             (ROOT/'MoveBounds.lean',ROOT/'Transfer.lean')}
    for d in (3,11):
        for j in (1,2,3):
            key,data=module(d,j)
            sources[key]=data
    sources['EvenChanges'],indices=even_module()
    return sources,indices


def run(work,args):
    work.mkdir(exist_ok=True,parents=True)
    sources,indices=generate()
    digests={k:sha256(v).hexdigest() for k,v in sources.items()}
    if digests!=json.loads(RECEIPT.read_text()):
        raise RuntimeError('source SHA-256 mismatch')
    for k,data in sources.items():
        (work/(k+'.lean')).write_bytes(data)
    (work/'indices.json').write_text(json.dumps(indices,sort_keys=True,indent=1)+'\n')
    print('Source digests agree for',len(sources),'modules.',flush=True)
    if args.generate_only:
        return
    lean=args.lean or ['lean']
    env=dict(os.environ,LEAN_PATH='.')
    version=subprocess.check_output(lean+['--version'],cwd=work,env=env,text=True)
    if 'version 4.19.0' not in version:
        raise RuntimeError('expected Lean 4.19.0, got '+version)
    for k in sources:
        print('Checking',k,flush=True)
        cmd=lean+['-j1','-s','65536','-DwarningAsError=true','-o',k+'.olean',k+'.lean']
        out=subprocess.check_output(cmd,cwd=work,env=env,text=True)
        print(out,end='',flush=True)
        if not (work/(k+'.olean')).stat().st_size or 'sorryAx' in out:
            raise RuntimeError('incomplete proof of '+k)
    print('All modules checked.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('use Python with assertions enabled')
    p=ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,help='keep files in a new or empty directory')
    p.add_argument('--generate-only',action='store_true')
    p.add_argument('--lean',nargs='+',help='Lean command and leading arguments, placed last')
    args=p.parse_args()
    if args.out is not None:
        if args.out.exists() and any(args.out.iterdir()):
            p.error('output directory must be empty')
        run(args.out.resolve(),args)
    else:
        with TemporaryDirectory() as work:
            run(Path(work),args)
