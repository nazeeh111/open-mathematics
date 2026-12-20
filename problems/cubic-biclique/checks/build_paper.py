#!/usr/bin/env python3
"""Create a one-file source archive and check two fresh pdfLaTeX builds."""
import argparse
from contextlib import nullcontext
import gzip
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parents[1]
EPOCH = 1797724800  # 20 December 2026, UTC


def archive(source):
    b = io.BytesIO()
    with gzip.GzipFile(fileobj=b, mode='wb', mtime=EPOCH, filename='') as gz:
        with tarfile.open(fileobj=gz, mode='w|', format=tarfile.USTAR_FORMAT) as t:
            member = tarfile.TarInfo('main.tex')
            member.mode, member.mtime, member.size = 0o644, EPOCH, len(source)
            t.addfile(member, io.BytesIO(source))
    return b.getvalue()


def compile_clean(folder, bundle, source):
    folder.mkdir()
    with tarfile.open(fileobj=io.BytesIO(bundle), mode='r:gz') as t:
        if t.getnames() != ['main.tex'] or not t.getmember('main.tex').isfile():
            raise RuntimeError('Unexpected archive member')
        unpacked = t.extractfile('main.tex').read()
    if unpacked != source:
        raise RuntimeError('Source mismatch')
    (folder/'main.tex').write_bytes(unpacked)
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(EPOCH), FORCE_SOURCE_DATE='1', TZ='UTC')
    for key in ('TEXMFHOME','TEXMFCONFIG','TEXMFVAR'):
        env[key] = str(folder / ('.' + key.lower()))
    for _ in range(3):
        run = subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error',
                              '-file-line-error','-interaction=nonstopmode','-recorder',
                              'main.tex'], cwd=folder, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(run.stdout.decode(errors='replace')[-2500:])
    log = (folder/'main.log').read_text(errors='replace')
    errors = [s for s in log.splitlines() if re.search(
        r'warning:|[Oo]verfull|[Uu]nderfull|[Mm]issing character|[Uu]ndefined|Rerun to', s, re.I)]
    if errors:
        raise RuntimeError(errors)
    pages = re.search(r'Output written on main.pdf \((\d+) pages?',log)
    if not pages:
        raise RuntimeError('No page count in log')
    return (folder/'main.pdf').read_bytes(), int(pages[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='replace paper.pdf and arxiv.tar.gz')
    parser.add_argument('--render',type=Path,help='render pages to a new directory with pdftoppm')
    parser.add_argument('--work-dir',type=Path,help='keep logs in a new build directory')
    args = parser.parse_args()
    source = (HERE/'paper/main.tex').read_bytes()
    dest = HERE/'arxiv.tar.gz'
    bundle = archive(source) if args.write else dest.read_bytes()
    if args.work_dir:
        args.work_dir.mkdir(parents=True, exist_ok=False)
        scratch = nullcontext(args.work_dir.resolve())
    else:
        scratch = tempfile.TemporaryDirectory(prefix='paper-')
    with scratch as tmp:
        first = compile_clean(Path(tmp)/'first', bundle, source)
        second = compile_clean(Path(tmp)/'second', bundle, source)
        if first != second:
            raise RuntimeError('Two builds disagree. Check the TeX distribution and timestamps.')
        pdf, pages = first
        print('Identical clean builds, pages', pages)
        if args.render:
            args.render.mkdir(parents=True,exist_ok=False)
            subprocess.run(['pdftoppm','-png','-scale-to','1300',str(Path(tmp)/'first/main.pdf'),
                            str(args.render/'page')],check=True)
            if len(list(args.render.glob('page-*.png'))) != pages:
                raise RuntimeError('Page rendering incomplete')
    if args.write:
        dest.write_bytes(bundle)
        (HERE/'paper.pdf').write_bytes(pdf)
    for file, data in [('main.tex',source),('arxiv.tar.gz',bundle),('recompiled PDF',pdf)]:
        print(hashlib.sha256(data).hexdigest(),file)
    if pdf != (HERE/'paper.pdf').read_bytes():
        print('Fresh PDF differs from the checked-in binary. Check engine and package versions.')


if __name__ == '__main__':
    main()
