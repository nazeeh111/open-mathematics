"""Create the self-contained source archive, with Lean and ancillary files."""
from io import BytesIO
from pathlib import Path
from runpy import run_path
import gzip
import re
import sys
import tarfile


def collect(root, project):
    paths = {'three.tex': (root/'three.tex').read_bytes()}
    for name in ['inputs.txt', 'check.py', 'envelope.py', 'profile.py', 'strip_lean.py',
                 'finite_lean.py', 'verify.sh', 'Check.lean']:
        paths['anc/'+name] = (root/'anc'/name).read_bytes()
    for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
        paths['anc/lean/'+name] = (project/name).read_bytes()
    paths['anc/lean/Prophet58.lean'] = b'import Prophet58.TrioComplete\n'
    generated = dict(run_path(str(root/'anc/finite_lean.py'))['render'](root/'anc/inputs.txt'))
    generated.update(run_path(str(root/'anc/strip_lean.py'))['render']())
    pending, seen = ['TrioComplete'], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        source = (project/'Prophet58'/(name+'.lean')).read_bytes()
        pending.extend(re.findall(r'^import Prophet58\.(\w+)$', source.decode(), re.M))
        if name in generated:
            if source != generated[name].encode():
                raise ArithmeticError('generated source differs for '+name)
        else:
            paths[f'anc/lean/Prophet58/{name}.lean'] = source
    if not generated.keys() <= seen:
        raise ArithmeticError('unreferenced generated module')
    print('Project modules', len(seen), 'of which generated', len(generated))
    return paths


def write(path, files):
    with path.open('wb') as out:
        with gzip.GzipFile(filename='', mode='wb', fileobj=out, mtime=0) as gz:
            with tarfile.open(mode='w', fileobj=gz, format=tarfile.USTAR_FORMAT) as tar:
                for name, data in sorted(files.items()):
                    info = tarfile.TarInfo(name)
                    info.size, info.mtime = len(data), 1797285600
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
    project = Path(sys.argv[2]) if len(sys.argv) == 3 else root.parent/'monotonicity/lean'
    write(Path(sys.argv[1]), collect(root, project))
