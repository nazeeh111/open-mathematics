"""Create the self-contained source archive, with Lean and ancillary files."""
from io import BytesIO
from pathlib import Path
from runpy import run_path
import gzip
import hashlib
import re
import sys
import tarfile


def collect(root, project):
    paths = {'moment.tex': (root/'moment.tex').read_bytes()}
    for name in ['affine.py', 'derivative.py', 'edges.py', 'prove.py', 'costs.sh', 'costs.sha256', 'verify.sh', 'Check.lean']:
        paths['anc/'+name] = (root/'anc'/name).read_bytes()
    old = root/'imports'
    if not old.is_dir():
        old = project.parent
    for line in paths['anc/costs.sha256'].decode('utf-8').splitlines():
        tag, name = line.split()
        src = Path(name)
        if src.is_absolute() or '..' in src.parts or src.parts[0] not in ('anc', 'audit', 'verified'):
            raise ValueError('bad cost path '+name)
        data = (old/name).read_bytes()
        if hashlib.sha256(data).hexdigest() != tag:
            raise ArithmeticError('cost input differs from the cited revision '+name)
        paths['anc/imported/'+name] = data
    for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
        paths['anc/lean/'+name] = (project/name).read_bytes()
    paths['anc/lean/Prophet58.lean'] = b'import Prophet58.MomentComplete\n'
    proposal = dict(run_path(str(root/'anc/prove.py'))['render']())
    pending, seen = ['MomentComplete'], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        source = (project/'Prophet58'/(name+'.lean')).read_bytes()
        pending.extend(re.findall(r'^import Prophet58\.(\w+)$', source.decode(), re.M))
        paths[f'anc/lean/Prophet58/{name}.lean'] = source
    if len(proposal) != 39:
        raise ArithmeticError('wrong number of subdivision modules')
    for name, text in proposal.items():
        if paths.get(f'anc/lean/Prophet58/{name}.lean') != text.encode('utf-8'):
            raise ArithmeticError('wrong subdivision for '+name)
    inventory = ''.join(hashlib.sha256(paths[path]).hexdigest()+'  '+path+'\n'
                        for path in sorted(paths) if path.startswith('anc/lean/'))
    if inventory != (root/'audit/lean.sha256').read_text(encoding='utf-8'):
        raise ArithmeticError('Lean project differs from the reviewed source inventory')
    print('Project modules', len(seen))
    return paths


def write(path, files):
    with path.open('wb') as out:
        with gzip.GzipFile(filename='', mode='wb', fileobj=out, mtime=0) as gz:
            with tarfile.open(mode='w', fileobj=gz, format=tarfile.USTAR_FORMAT) as tar:
                for name, data in sorted(files.items()):
                    info = tarfile.TarInfo(name)
                    info.size, info.mtime = len(data), 1797315600
                    tar.addfile(info, BytesIO(data))
    with tarfile.open(path, mode='r:gz') as archive:
        if archive.getnames() != sorted(files):
            raise ArithmeticError('archive manifest mismatch')
        for name, value in files.items():
            if archive.extractfile(name).read() != value:
                raise ArithmeticError('archive mismatch for '+name)
    print('Archive files', len(files))


if __name__ == '__main__':
    root = Path(__file__).resolve().parent.parent
    if len(sys.argv) not in (2, 3):
        raise SystemExit('Expected an output archive and optional Lean project path')
    default = root/'project'
    if not default.is_dir():
        default = root.parent/'monotonicity/lean'
    project = Path(sys.argv[2]) if len(sys.argv) == 3 else default
    write(Path(sys.argv[1]), collect(root, project))
