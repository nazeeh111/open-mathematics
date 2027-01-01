"""Create deterministic source archives and compile their exact contents.

Requires Python 3.11+, pdfLaTeX, amsart, amsmath, amssymb, microtype,
booktabs, geometry, hyperref and, for the illustrated articles,
newtx, Latin Modern, TeX Gyre and TikZ. By default compare the bundled source
bytes with a fresh pack and compile them into a temporary directory.
Use --write to regenerate the archives and PDFs.
"""
import argparse
import gzip
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

ROOT=Path(__file__).resolve().parent
EPOCH=1797724800
LEAN=['lean/*.lean','lean/README.md','lean/lean-toolchain','lean/lakefile.toml',
      'lean/lake-manifest.json','lean/replay.json']
AUXILIARY={
    'integral': ['integral/*.py','integral/*.cpp','integral/*.csv','integral/*.lean','integral/records/*.json',
                 'integral/README.md',*LEAN],
    'opposite': ['opposite/*.py','opposite/*.csv','opposite/*.lean','opposite/README.md',
                 'opposite/records/*.json','orbits/unit/*.json',*LEAN],
    'quantized': ['quantized/*.py','quantized/*.csv','quantized/*.lean','quantized/README.md',
                  'quantized/records/*.json','quantized/*.json','requirements.txt',
                  'orbits/unit/*.json','figures/rounding.py',
                  'rounding.md','dispersion/large/mod-24.json','pairs/witness/mod-24-1-omega.json',*LEAN],
    'pairs': ['pairs/*.py','pairs/*.csv','pairs/*.lean','pairs/README.md','pairs/records/*.json','pairs/witness/*.json',
              'orbits/unit/*.json','dispersion/large/mod-*.json','dispersion/verify.py',
              'dispersion/compact.py','dispersion/kernel.py','dispersion/audit.py',
              'dispersion/audit_large.py','requirements.txt',*LEAN],
    'dispersion': ['dispersion/*.py','dispersion/*.csv','dispersion/*.lean','dispersion/README.md',
              'dispersion/records/*.json','dispersion/large/*.json',
              'tilt/records/*.json','orbits/unit/*.json',*LEAN],
    'tilt': ['tilt/*.py','tilt/*.csv','tilt/*.lean','tilt/README.md',
             'tilt/records/*.json','orbits/unit/*.json','orbits/scale/*.json',
             'requirements.txt',*LEAN],
    'spread': ['spread/examples/*.json','spread/*.py','spread/*.lean','spread/*.csv','spread/README.md',
               'spread/records/*.json','spread/stress/*.json','orbits/unit/*.json',
               'certificates/frames/m8-refined.json','certificates/frames/m9.json',
               'certificates/frames/m10.json',*LEAN],
    'completion': ['completion/*.py','completion/*.lean','completion/*.csv','completion/README.md',
                   'completion/certificates/*.json.gz','completion/large/*.json.gz','completion/aimed.json',
                   'four/exact.py','certificates/frames/m4.json',
                   'certificates/frames/m5-refined.json','certificates/frames/m6.json','requirements.txt',*LEAN],
    'unsigned': ['unsigned/*.py','unsigned/*.lean','unsigned/*.json','unsigned/*.csv',
                 'unsigned/README.md','unsigned/flags/*.json','unsigned/tables/*.json',
                 'unsigned/lifts/*.json','four/patterns.py','four/exact.py',
                 'four/equilibrium.py','four/certificates/class-06.json',
                 'certificates/frames/m4.json','certificates/frames/m5-refined.json',
                 'certificates/frames/m6.json','requirements.txt',*LEAN],
    'symmetry': ['symmetry/*.py','symmetry/*.cpp','symmetry/*.lean','symmetry/README.md',
                 'symmetry/orders/*.json','symmetry/arrays/*.json','elliptic/rate.py',
                 'elliptic/finite.py','certificates/cyclic/*.json','requirements.txt',*LEAN],
    'paper': ['design/strip.py'],
    'lines': ['lines/*.py','lines/README.md','lines/examples/*.json',*LEAN],
    'orbits': ['orbits/*.py','orbits/*.md','orbits/*.csv','orbits/unit/*.json',
               'orbits/floor/*.json','orbits/scale/*.json',*LEAN,
               'certificates/frames/m4.json','certificates/frames/m5-refined.json',
               'certificates/frames/m6.json','certificates/frames/m7.json',
               'certificates/paley/p17.json','certificates/paley/p29.json',
               'certificates/paley/screen29.json','certificates/paley/screen37.json',
               'certificates/paley/representatives37.txt.gz',
               'design/certify.py','design/experiment.py','design/check_balance.py',
               'design/balance.py','design/reduce.py','design/cyclic.py','design/check_cyclic.py',
               'design/search.py','design/check_paley.py','design/shortlist.py','design/paley.py',
               'design/replay_paley.py','design/projective.cpp','design/cross.cpp','requirements.txt'],
    'gain': ['gain/*.py','gain/*.lean','gain/README.md','gain/tail.jsonl','gain/spectra.csv',*LEAN,
             'gain/weights/*.json','gain/weights.csv','gain/noise.csv',
             'orbits/unit/*.json','orbits/scale/*.json',
             'certificates/frames/m8-refined.json','requirements.txt',
             'crowding/profile_frames.py','crowding/verify_profile.py',
             'certificates/frames/m4.json','certificates/frames/m5-refined.json',
             'certificates/frames/m6.json'],
    'positive': ['design/spectral.py','design/two_extra.py'],
    'spectrum': [],
    'concentration': [],
    'near': [],
    'incidence': [],
    'crowding': ['crowding/*.py','crowding/README.md','crowding/examples/*.json',
                 'crowding/deletions/*.json'],
    'volumes': ['volumes/*.py','volumes/README.md','volumes/examples/*.json',
                'crowding/profile_frames.py','crowding/verify_profile.py',
                'certificates/frames/m5-refined.json','certificates/frames/m6.json',
                'certificates/frames/m7.json'],
    'smoothing': [],
    'exchange': ['exchange/*.py','exchange/README.md'],
    'radius': ['radius/*.py','radius/README.md','radius/refinement.txt','radius/*.json',
               'radius/certificates/class-*.json','radius/refined/*.json',
               'criteria/check.py','criteria/systems.py','criteria/generate.py',
               'four/*.py','four/certificates/class-*.json',
               'design/certify.py','decoder/recover.py','requirements.txt'],
    'criteria': ['criteria/*.py','criteria/README.md','criteria/*.json',
                 'criteria/certificates/*.json','four/*.py','four/certificates/*.json',
                 'requirements.txt','design/certify.py','design/independent.py',
                 'decoder/check_amplify.py','decoder/verify.py'],
    'elliptic': ['elliptic/*.py','elliptic/README.md','elliptic/tangents.txt',
                 'certificates/elliptic/*.json','design/certify.py',
                 'design/search.py','design/independent.py','requirements.txt'],
    'seven': ['four/*.py','four/README.md','four/certificates/class-*.json','requirements.txt'],
    'designs': ['design/*.py','design/*.cpp','design/README.md','requirements.txt',
                'data/*.csv','certificates/elliptic/grid-10.json','certificates/frames/*.json',
                'certificates/tight/*.json','certificates/cyclic/*.json',
                'certificates/paley/*.json','certificates/paley/representatives37.txt.gz'],
    'recovery': ['decoder/*.py','decoder/README.md','certificates/recovery/*.json',
                 'certificates/amplification/*.json','certificates/frames/*.json',
                 'design/certify.py','design/accelerate.py','design/schur.cpp',
                 'requirements.txt']
}


def members(name):
    paths={f'{name}.tex': (ROOT/f'{name}.tex').read_bytes()}
    for pattern in AUXILIARY[name]:
        candidates=list(ROOT.glob(pattern))
        if not candidates:
            raise ValueError(f'no match for {pattern}')
        for p in candidates:
            label='anc/'+p.relative_to(ROOT).as_posix()
            if label in paths or not p.is_file() or p.is_symlink():
                raise ValueError(label)
            paths[label]=p.read_bytes()
    return paths


def package(paths):
    out=io.BytesIO()
    with gzip.GzipFile(fileobj=out,mode='wb',filename='',mtime=0) as raw:
        with tarfile.open(fileobj=raw,mode='w',format=tarfile.USTAR_FORMAT) as bundle:
            for label,data in sorted(paths.items()):
                info=tarfile.TarInfo(label)
                info.size=len(data)
                info.mtime=EPOCH
                bundle.addfile(info,io.BytesIO(data))
    return out.getvalue()


def unpack(payload,paths,folder):
    pending=set(paths)
    with tarfile.open(fileobj=io.BytesIO(payload),mode='r:gz') as f:
        for t in f:
            if t.name not in pending or not t.isfile() or t.size!=len(paths[t.name]):
                raise ValueError(f'unexpected archive entry {t.name}')
            data=f.extractfile(t).read()
            if data!=paths[t.name]:
                raise ValueError(f'wrong contents for {t.name}')
            pending.remove(t.name)
            dest=folder/t.name
            dest.parent.mkdir(exist_ok=True,parents=True)
            with dest.open('xb') as out:
                out.write(data)
    if pending:
        raise ValueError(f'missing archive entries {pending}')


def compile_tex(name,folder):
    env=dict(os.environ,SOURCE_DATE_EPOCH=str(EPOCH),FORCE_SOURCE_DATE='1')
    for _ in range(3):
        result=subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error',
                               '-interaction=nonstopmode',name+'.tex'],
                              cwd=folder,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(result.stdout.decode(errors='replace')[-3000:])
    log=(folder/f'{name}.log').read_text(errors='replace')
    issues=[line for line in log.splitlines()
            if re.search(r'Missing character|[Uu]ndefined|[Oo]verfull|Warning|[Uu]nderfull',line)]
    if issues:
        raise RuntimeError('\n'.join(issues))
    print(next(line for line in log.splitlines() if 'Output written on' in line))
    return (folder/f'{name}.pdf').read_bytes()


def build(name,folder,write,match):
    folder.mkdir()
    paths=members(name)
    archive=ROOT/f'{name}-arxiv.tar.gz'
    pdf=ROOT/f'{name}.pdf'
    payload=package(paths) if write else archive.read_bytes()
    unpack(payload,paths,folder)
    data=compile_tex(name,folder)
    if write:
        for path,content in [(archive,payload),(pdf,data)]:
            tmp=path.with_suffix(path.suffix+f'.{os.getpid()}.tmp')
            with tmp.open('xb') as f:
                f.write(content)
            tmp.replace(path)
    same=pdf.read_bytes()==data
    print(name,len(paths),'source files, compiled PDF SHA256',hashlib.sha256(data).hexdigest(),
          'same bytes' if same else 'different bytes (check TeX versions and build environment)',
          flush=True)
    if not same and match:
        raise ValueError(f'PDF differs for {name}')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('names',nargs='*',help='paper stems, default all')
    p.add_argument('--write',action='store_true',help='replace source archives and PDFs')
    p.add_argument('--match',action='store_true',help='require the same PDF bytes')
    p.add_argument('--keep',type=Path,help='new output folder for extracted builds')
    args=p.parse_args()
    names=args.names or list(AUXILIARY)
    if len(set(names))!=len(names) or any(k not in AUXILIARY for k in names):
        p.error('choose distinct names from '+', '.join(AUXILIARY))
    if args.write and args.match:
        p.error('check existing PDFs with --match, rebuild them with --write')
    with tempfile.TemporaryDirectory() as temp:
        out=Path(temp)
        if args.keep:
            args.keep.mkdir(parents=True)
            out=args.keep.resolve()
        for name in names:
            build(name,out/name,args.write,args.match)
