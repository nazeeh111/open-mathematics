"""Assemble source subset from an actual OpenAI checkout; no generated oleans."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile

root = Path(__file__).resolve().parent
info = json.loads((root/'sources.json').read_text())
paper = info['manuscript']+'/build/verification/'
prefix = 'OAI.Geometry.PlaneColoring.'
native = 'lean/scripts/plane-coloring/'
# Generated later by the upstream Lake targets.
jobs = {prefix + x for x in ['Band.CertificateData', 'Parity.Verified.Jobs',
        'Pipes.CertRaw.Jobs', 'Sixfold.Cut.Jobs', 'Sixfold.TileVerified.Jobs']}


def git(repo,*args):
    return subprocess.check_output(['git', '-C', repo, *args],text=True).strip()


def scan(repo):
    if git(repo, 'rev-parse', 'HEAD') != info['commit']:
        raise ValueError('wrong revision')
    subtrees = ['lean/OAI/Geometry/PlaneColoring', native, paper]
    selected = {x for x in info['files'] if x.startswith('lean/')}
    selected.update(git(repo,'ls-tree','-r','--name-only','HEAD','--',*subtrees).splitlines())
    # Modules for the upstream native decoder and generated definitions.
    lake = (repo/'lean/lakefile.lean').read_text()
    region = lake[lake.index('lean_lib OAI.Tactic.CertificateNative'):lake.index('section PlaneColoring')]
    start = {x[5:-5].replace('/','.') for x in selected if x.startswith('lean/OAI/') and x.endswith('.lean')}
    start.update(re.findall(r'\.one +\x60(OAI\.[\w.]+)',region))
    def imports(name):
        src=(repo/name).read_text()
        return set(re.findall(r'^\s*(?:(?:public|private|all|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',src,re.M))
    start.update(imports(native+'ExportPlaneColoring.lean'))
    # The generated relation jobs have an extra root that never occurs
    # in a static proof import. Follow the generator's own literal list.
    relation = (repo/native/'driver/relation_modules.py').read_text()
    compiler = re.search(r'^    compiler = (\[.*\])$', relation, re.M)
    if compiler is None:
        raise ValueError('missing generated compiler imports')
    start.update(json.loads(compiler[1]))
    used = set()
    while start:
        m=start.pop()
        if m in jobs or m in used:
            continue
        if not m.startswith('OAI.'):
            if m.split('.')[0] not in {'Mathlib','Lean','Init','Std'}:
                raise ValueError('unaccounted import '+m)
            continue
        name='lean/'+m.replace('.','/')+'.lean'
        selected.add(name)
        used.add(m)
        start.update(imports(name))
    return sorted(selected)


def archive(repo, target):
    files = scan(repo)
    # Compare contents against the commit, even on a modified worktree.
    hashes = {}
    modes = {}
    for i in range(0, len(files), 160):
        for line in git(repo,'ls-tree','-r','HEAD','--', *files[i:i+160]).splitlines():
            left, name = line.split('\t')
            mode, typ, digest = left.split()
            if typ != 'blob' or mode not in {'100644','100755'}:
                raise ValueError('expected a regular Git file: '+name)
            hashes[name], modes[name] = digest,int(mode,8)
    if set(hashes)!=set(files):
        raise ValueError("incomplete tree")
    with zipfile.ZipFile(target,'x') as z:
        for name in files:
            data=(repo/name).read_bytes()
            key=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
            if key!=hashes[name]:
                raise ValueError('source differs from Git: '+name)
            entry=zipfile.ZipInfo(name,(2026,12,31,0,0,0))
            entry.create_system=3
            entry.external_attr=modes[name]<<16
            z.writestr(entry,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    print(len(files),'files,',sum(x.startswith('lean/OAI/') and x.endswith('.lean') for x in files),
          'Lean proof modules, all matched Git')
    print(hashlib.sha256(target.read_bytes()).hexdigest(),target.name)


if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('checkout',type=Path)
    a.add_argument('output',type=Path)
    args=a.parse_args()
    archive(args.checkout,args.output)
