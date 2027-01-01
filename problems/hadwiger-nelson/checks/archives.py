"""Build or audit the two single-source preprint archives, with ancillary inputs."""
import argparse
import hashlib
from pathlib import Path
import re
import zipfile

ROOT=Path(__file__).resolve().parents[1]
MODELS={'orbit.py','orbit.mjs','orbit.json','examples.py','sharp.py','sizes.json','sizes.py','census.py',
        'census.json','census-audit.mjs'}
README="""The article is main.tex. All figures, references and typography are
defined there. Run pdflatex -halt-on-error -no-shell-escape main.tex
three times to settle cross-references. No external figure files are required.

Selected supporting material is in the anc directory. Commands below
assume that working directory. Lean 4.19 with the pinned Mathlib package
checks the local results via lake build and lake env lean Acceptance.lean
inside lean/. The proof of the seven-colour plane theorem is by OpenAI.
The full external proof and certificate bundles have separate replay
instructions at
https://github.com/nazeeh111/open-mathematics/tree/research/plane-six/problems/hadwiger-nelson/formal
"""

def check(flag,label):
    if not flag:
        raise ValueError(label)


def contents(name):
    tex=(ROOT/(name+'.tex')).read_bytes()
    source=tex.decode()
    check(source.count(r'\documentclass')==1,name)
    check(not re.search(r'\\(?:input|includegraphics|include|bibliography)\{',source),name)
    check(not any(x in source for x in ("/Users/", ".work/", "##")),name)
    data={'main.tex':tex}
    def add(path):
        data['anc/'+path]=(ROOT/path).read_bytes()
    for p in sorted((ROOT/'lean').iterdir()):
        if p.is_file() and (p.suffix in {'.lean','.toml','.json'} or p.name=='lean-toolchain'):
            add('lean/'+p.name)
    add('formal/LICENSE-OpenAI')
    add('formal/Resolution.lean')
    if name=='seven':
        for path in ('marginals.md','search/algebraic.py','checks/algebraic_test.py'):
            add(path)
        for p in sorted(MODELS):
            add('checks/'+p)
        note="""Run python3 -B checks/sizes.py to generate the 22 actions and
their finite arithmetic. Check the polynomial search with
python3 -B checks/algebraic_test.py. Run python3 -B checks/census.py and then
node checks/census-audit.mjs for the 32 isomorphism types and distances.
Run node checks/orbit.mjs to compare the figure against the Lean tables.
The upstream specialization in formal/Resolution.lean requires Lean 4.34.1.
"""
    else:
        for group in ('checks','search'):
            for p in sorted((ROOT/group).iterdir()):
                if p.name=='archives.py':
                    continue
                if p.is_file() and p.suffix in {'.cpp','.py','.mjs','.gz','.json','.txt'}:
                    add(group+'/'+p.name)
        for p in sorted(ROOT.glob('*.md')):
            if p.name not in ('README.md','audit.md'):
                add(p.name)
        note="""Run python3 -B checks/run.py with Python 3.10+, Node.js 20+
and a C++17 compiler supporting signed 128-bit integers. No packages
need to be downloaded for these checks. The graph group may require
several hundred MB. Search programs are separate from verification.
"""
    for page in ('orbit.html','circles.html'):
        # The article PDF and the other note's pages are absent from this ZIP.
        # Remove links to missing files without altering the figure logic.
        html=(ROOT/page).read_text()
        def link(m):
            href=m[1].split('#')[0]
            return m[0] if (href.startswith('https://') or href in ('orbit.html','circles.html')
                    or 'anc/'+href in data) else m[2]
        data['anc/'+page]=re.sub(r'<a href="([^"]+)"[^>]*>(.*?)</a>',link,html).encode()
    for path in re.findall(r'\\(?:paperfile|file)\{((?:lean|formal|checks|search)/[^}]+)\}',source):
        check('anc/'+path.replace(r'\_','_') in data,path)
    data['anc/README.txt']=(README+'\n'+note).encode()
    return data


def make(name,write):
    path=ROOT/(name+'-source.zip')
    data=contents(name)
    if write:
        with zipfile.ZipFile(path,'w') as z:
            for fname,raw in data.items():
                zi=zipfile.ZipInfo(fname,(2027,1,1,0,0,0))
                zi.create_system=3
                zi.external_attr=0o100644<<16
                z.writestr(zi,raw,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(path) as z:
        check(z.testzip() is None,path)
        check(set(z.namelist())==set(data) and len(z.namelist())==len(data),path)
        for f,raw in data.items():
            check(z.read(f)==raw,f)
    print(path.name,len(data),'entries',hashlib.sha256(path.read_bytes()).hexdigest())


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--write',action='store_true',help='rebuild archives before verification')
    args=a.parse_args()
    for item in ('seven','unit-circles'):
        make(item,args.write)
