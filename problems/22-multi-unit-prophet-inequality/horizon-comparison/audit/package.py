"""Reconstruct the human proof and its self-contained ancillary sources."""
import hashlib
from pathlib import Path
import runpy
import sys
import tarfile

def collect(here):
    problem = here.parent
    costs = problem / 'uniform-lower-bound'
    common = runpy.run_path(str(costs / 'audit' / 'package.py'))
    sources = common['collect'](costs, problem / 'monotonicity' / 'lean')
    del sources['reach.tex']
    sources['comparison.tex'] = (here / 'comparison.tex').read_bytes()
    for name in ('spacing.py', 'layers.py'):
        sources['anc/'+name] = (here / 'anc' / name).read_bytes()
    for name in ('affine.py','derivative.py','prove.py','edges.py'):
        sources['anc/'+name] = (problem/'stopped-moment'/'anc'/name).read_bytes()
    for name in ('anc/alternate/rect.cpp', 'anc/alternate/edge.py'):
        sources[name] = (here / name).read_bytes()
    import re
    names = re.findall(r'\\texttt\{(anc/[^}]+)\}',sources['comparison.tex'].decode())
    for name in names:
        if name not in sources and not any(p.startswith(name+'/') for p in sources):
            raise ArithmeticError('missing source named in article '+name)
    return common, sources

def main():
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 -I -B audit/package.py /path/to/archive.tar.gz')
    here = Path(__file__).resolve().parent.parent
    common, sources = collect(here)
    out = Path(sys.argv[1])
    common['write'](out, sources)
    with tarfile.open(here.parent/'uniform-lower-bound'/'arxiv.tar.gz','r:gz') as original:
        prior = [x for x in original.getmembers() if x.name.startswith('anc/') and x.isfile()]
        changes = {item.name: hashlib.sha256(original.extractfile(item).read()).hexdigest()
                   for item in prior if original.extractfile(item).read() != sources[item.name]}
        if changes != {'anc/alternate/rect.cpp':
                       '823429346cdab75831db0ea0c5e1739adc2aa352700dfc23849b7e0652ba22df'}:
            raise ArithmeticError(changes)
    print('Identical prior calculation and Lean files', len(prior)-len(changes))
    print('Corrected the left extension in anc/alternate/rect.cpp')
    print('SHA256',hashlib.sha256(out.read_bytes()).hexdigest())
if __name__ == '__main__':
    main()
