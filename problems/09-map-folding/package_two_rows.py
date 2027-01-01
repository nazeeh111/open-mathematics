"""Build the AMS article in a fresh directory and replay its source archive.

Run from any directory with Python 3.10+ and pdflatex on PATH.
No shell escape, network fetches or external artwork are used.
"""
from hashlib import sha256
from pathlib import Path
import gzip
import io
import os
import re
import subprocess
import sys
import tarfile
import tempfile
from contextlib import nullcontext

root = Path(__file__).resolve().parent
epoch = 1798761600
stem = 'two-rows'
name = stem+'.tex'
paper = stem+'.pdf'
pack = stem+'-arxiv.tar.gz'


def build(path, source):
    path.mkdir()
    (path/name).write_bytes(source)
    env = dict(os.environ, HOME=str(path), TEXINPUTS='.'+os.pathsep,
               TEXMFVAR=str(path/'var'), TEXMFHOME=str(path/'home'),
               TEXMFCONFIG=str(path/'config'), SOURCE_DATE_EPOCH=str(epoch),
               FORCE_SOURCE_DATE='1', TZ='UTC')
    for i in range(3):
        cmd = ['pdflatex','-no-shell-escape','-interaction=nonstopmode',
               '-halt-on-error','-file-line-error',name]
        res = subprocess.run(cmd,cwd=path,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if res.returncode:
            raise RuntimeError(res.stdout[-2000:].decode(errors='replace'))
    log = (path/(stem+'.log')).read_text(errors='replace')
    # Hyperref loads infwarerr. Its package description contains the
    # literal text "info/warning/error messages", which is metadata.
    bad = [line for line in log.splitlines() if re.search(
        r'overfull|underfull|warning\b|invalid|undefined|missing character|\.pk[>{]',
        line.replace('Providing info/warning/error messages (HO)',''),re.I)]
    if bad:
        raise RuntimeError('\n'.join(bad)[:1800])
    print(next(line for line in log.splitlines() if 'Output written on' in line))
    return (path/paper).read_bytes()


def main():
    source = (root/name).read_bytes()
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tar:
        item = tarfile.TarInfo(name)
        item.size = len(source)
        item.mode = 0o644
        item.mtime = epoch
        tar.addfile(item,io.BytesIO(source))
    archive = io.BytesIO()
    with gzip.GzipFile(filename='',mode='wb',fileobj=archive,mtime=epoch) as zipped:
        zipped.write(buf.getvalue())
    data = archive.getvalue()
    with tarfile.open(fileobj=io.BytesIO(data),mode='r:gz') as tar:
        if tar.getnames()!=[name] or not tar.getmember(name).isfile():
            raise RuntimeError("Unexpected archive content")
        restored = tar.extractfile(name).read()
    # With --logs, retain both .log files and the extracted source in a
    # specified new directory for independent inspection.
    if '--logs' in sys.argv:
        path = Path(sys.argv[sys.argv.index('--logs')+1]).resolve()
        path.mkdir()
        work = nullcontext(path)
    else:
        work = tempfile.TemporaryDirectory(dir=root,prefix='.ams-')
    with work as tmp:
        tmp = Path(tmp)
        pdf = build(tmp/'source',source)
        if source!=restored or build(tmp/'archive',restored)!=pdf:
            raise RuntimeError('Archive rebuild differs')
        for f,b in [(paper,pdf),(pack,data)]:
            if '--check' in sys.argv:
                if (root/f).read_bytes()!=b:
                    raise RuntimeError(f+' differs from the local build')
            else:
                (tmp/f).write_bytes(b)
                (tmp/f).replace(root/f)
            print(sha256(b).hexdigest(),f)
    print('Source-only archive rebuilt byte for byte.')


if __name__=='__main__':
    main()
