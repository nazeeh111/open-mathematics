"""Reproduce the length-164 exclusion. See reproduction.md for scope.

The default replays both archived transcripts, the short-table receipts
and all lag certificates. It does not run the trillion-label enumerations.
Use --stage all in a separate work directory for those enumerations.
"""
if not __debug__:
    raise RuntimeError("verification requires assertions enabled")

import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
CERT=HERE/'certified'
PYTHON=sys.executable


def digest(data):
    return sha256(data).hexdigest()


def run(name,*args):
    subprocess.run([PYTHON,str(HERE/(name+'.py')),*map(str,args)],
                   cwd=ROOT,check=True)


def proof_receipt(n,folder=CERT):
    """Bind the archived proof receipts to the exact parsed input bytes.

    This is a receipt check. The separate Lean commands rebuild the proof.
    """
    raw=(folder/('signs.tsv' if n==164 else 'signs82.tsv')).read_bytes()
    lines=raw.splitlines(keepends=True)
    counts=Counter(x.decode('ascii').split()[3] for x in lines)
    assert raw.endswith(b'\n') and b'\r' not in raw
    if n==82:
        short=json.loads((folder/'short.json').read_bytes())
        assert short['sha256']==digest(raw) and short['feasible']==len(lines)==76
        assert short['signs']==dict(counts)=={'parity':68,'mod8':8}
        assert short['folds']==1<<20
        assert short['noninvertible']+short['inconsistent']+short['affine']==short['folds']
        assert short['lifted']==short['rejected']+short['feasible']
    report=json.loads((folder/f'lean-{n}.json').read_bytes())
    assert report['length']==n and report['entries']==len(lines)
    assert report['table']==digest(raw)
    assert report['generator']==digest((ROOT/'lean/verify_selector_table.py').read_bytes())
    for file,h in report['dependencies'].items():
        assert Path(file).name==file
        if file.endswith('.lean'):
            assert digest((ROOT/'lean'/file).read_bytes())==h
    pos=0
    for unit in report['units']:
        size=unit['rows']
        assert 0<size<=32
        tag=digest(b''.join(lines[pos:pos+size]))
        assert tag==unit['table'] and unit['name']==f'Signs{n}_{tag[:24]}'
        pos+=size
    assert pos==len(lines)
    assert report['aggregate']['name']==f'SignTable{n}'
    for unit in report['units']+[report['aggregate']]:
        assert unit['axioms']==(
            f"'{unit['name']}.result' depends on axioms: [propext, Classical.choice, Quot.sound]")
    print('proof receipt',n,len(lines),dict(counts),flush=True)


def archived():
    from check82 import audit
    shorter,counts=audit(CERT/'82')
    assert shorter==(CERT/'signs82.tsv').read_bytes()
    assert counts==json.loads((CERT/'short.json').read_bytes())
    print('both archived 82 runs',counts['folds'],counts['feasible'],flush=True)
    run('domain_check')
    for n,suffix in [(82,'82'),(164,'')]:
        proof_receipt(n)
        run('lag_certificates',n,CERT/f'signs{suffix}.tsv',CERT/f'lags{suffix}.jsonl')
    run('receipt_check')
    run('transpose_audit')


def compile_all(work,compiler):
    # Preserve the executable identities in a resumed recording.
    pin=work/'build.json'
    specs={'mixed':('vector',34),'fourth':('quarter',32),
           'high':('unbalanced',None),'opposite':('transpose',None),
           'control':('vector_control',None)}
    folder=work/'bin'
    folder.mkdir(parents=True,exist_ok=True)
    files=['split.cpp']+[f'{src}.cpp' for src,_ in specs.values()]
    sources={file:digest((HERE/file).read_bytes()) for file in files}
    if not pin.exists():
        for name,(src,width) in specs.items():
            flags=['-O3','-std=c++17','-pthread']
            if width:
                flags+=['-Wno-return-type',f'-DFIX={width}']
            subprocess.run([compiler,*flags,str(HERE/f'{src}.cpp'),'-o',str(folder/name)],check=True)
        rec={'inputs':sources,'binaries':{n:digest((folder/n).read_bytes()) for n in specs}}
        pin.write_text(json.dumps(rec,sort_keys=True,indent=2)+'\n')
    actual=json.loads(pin.read_bytes())
    assert actual['inputs']==sources
    assert actual['binaries']=={n:digest((folder/n).read_bytes()) for n in specs}


def check_short(work,compiler):
    folder=work/'short'
    subprocess.run([PYTHON,str(HERE/'check82.py'),str(folder),'--compiler',compiler],
                   cwd=ROOT,stdout=(work/'result82.json').open('w'),check=True)
    assert json.loads((work/'result82.json').read_bytes())==json.loads((CERT/'short.json').read_bytes())
    assert (folder/'signs82.tsv').read_bytes()==(CERT/'signs82.tsv').read_bytes()
    run('lag_certificates',82,folder/'signs82.tsv',CERT/'lags82.jsonl')


def controls(folder,table):
    from receipt_check import factor,exact,REG
    from vector_compare import compare
    run('vector_compare',folder/'control',folder/'mixed',folder/'fourth')
    # Include known nonempty intervals and compare actual solutions.
    used=Counter()
    for row in table.read_text().splitlines():
        tag,s,t,kind=row.split()
        a,b,u=map(int,tag)
        if a+b!=4 or used[tag]>=2:
            continue
        s,t=int(s,16),int(t,16)
        sw=int(a<b)
        h=exact(s,factor(a,b,u))
        k=exact(t,factor(4-a,4-b,3-u))
        branch=max(a,b)
        binname,width=('mixed',34) if branch==3 else ('fourth',32)
        i=(h>>1)%(1<<40)
        prefix=i%(1<<width)
        compare(folder/binname,folder/'control',sw,branch,width,prefix,prefix+1)
        label=(t>>1)%(1<<40)
        pre=label%(1<<33)
        for exe,par,values in [
                (binname,[sw,branch,prefix,prefix+1,1],(i,h,k)),
                ('opposite',[branch,sw,pre,pre+1,1],(label,k,h))]:
            p=subprocess.run([str(folder/exe),*map(str,par)],capture_output=True,check=True)
            got={(int(i),int(x,16),int(y,16)) for i,x,y in
                 (line.split() for line in p.stdout.splitlines())}
            assert values in got
        used[tag]+=1
    assert used==Counter({tag:2 for tag in ('312','132','402','042')})
    for sw in (0,1):
        pre=(REG[2]>>1)%(1<<33)
        p=subprocess.run([str(folder/'opposite'),'4',str(sw),str(pre),str(pre+1),'1'],
                         capture_output=True,check=True)
        assert int(p.stderr.split()[8])==1
    print('positive interval controls',dict(used))


def compare_full(work):
    out=work/'rebuilt'
    run('scan_audit',work,'--publish','--output',out)
    for name in ('signs.tsv','cover.jsonl.gz'):
        def read(p):
            data=(p/name).read_bytes()
            return gzip.decompress(data) if name.endswith('.gz') else data
        assert read(out)==read(CERT)
    def counts(folder):
        d=json.loads((folder/'counts.json').read_bytes())
        d.pop('binaries')
        return d
    assert counts(out)==counts(CERT)
    run('receipt_check',out)
    run('transpose_audit','--from-run',work/'dual')
    print('all native outputs match the archived records')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stage',choices=['archive','short','build','controls','high',
                                        'mixed','fourth','opposite','compare','all'],
                   default='archive')
    p.add_argument('--work',type=Path)
    p.add_argument('--compiler',default='c++')
    p.add_argument('--threads',type=int,default=1)
    args=p.parse_args()
    stage=args.stage
    if stage=='archive':
        archived()
        return
    if args.work is None or args.threads<1:
        p.error('use --work DIRECTORY and a positive thread count')
    root=args.work.resolve()
    if root==ROOT or root==HERE or root==CERT or CERT in root.parents:
        p.error('use a separate work directory')
    root.mkdir(parents=True,exist_ok=True)
    bin=root/'bin'
    def requested(what):
        return stage in ('all',what)
    if requested('short'):
        check_short(root,args.compiler)
    if stage not in ('short','compare'):
        compile_all(root,args.compiler)
    if requested('controls'):
        controls(bin,CERT/'signs.tsv')
    tail=['--threads',args.threads]
    if requested('high'):
        run('unbalanced_run',root/'unbalanced',bin/'high',*tail)
    if requested('mixed'):
        run('vector_run',root/'mixed',bin/'mixed',3,*tail)
    if requested('fourth'):
        run('vector_run',root/'fourth',bin/'fourth',4,'--fix',32,'--width',24,'--stop',256,*tail)
    if requested('opposite'):
        for a in (3,4):
            for sw in (0,1):
                run('transpose_run',root/'dual',bin/'opposite',a,sw,*tail)
    if requested('compare'):
        compare_full(root)
        archived()


if __name__=='__main__':
    main()
