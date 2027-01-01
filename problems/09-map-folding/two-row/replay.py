"""Build an offline proof and test archive independently of the arXiv source.

The repository and the extracted package both use the pinned sources in
evidence/inputs.sha256. No Git history, downloads or local build cache.
"""
import gzip
from hashlib import sha256
import io
from pathlib import Path
import re
import sys
import tarfile

from audit import manifest

ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT/'two-rows-replay.tar.gz'
EPOCH = 1798675200
PREFIX = 'two-rows/'


def collect():
    pinned = (ROOT/'two-row/evidence/inputs.sha256').read_text()
    if manifest()!=pinned:
        raise ValueError('the proof and test inputs changed')
    files = {s.split('  ',1)[1] for s in pinned.splitlines()}
    files.update({
        'two-rows.tex','two-rows.pdf','two-rows-arxiv.tar.gz',
        'two-rows.md','joint-replay.md','package_two_rows.py','two-row/figures/pages.png',
        'two-row/audit.py','two-row/replay.py','verification.md','verify-long.sh','grid-hardness.pdf'
    })
    for item in (ROOT/'two-row/evidence').iterdir():
        if item.is_file() and item.suffix in {'.txt','.sha256'}:
            files.add(str(item.relative_to(ROOT)))
    data = {}
    for name in sorted(files):
        if Path(name).is_absolute() or '..' in Path(name).parts:
            raise ValueError(name)
        path = ROOT/name
        if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(ROOT):
            raise ValueError('missing or invalid member '+name)
        data[name] = path.read_bytes()
    for name,body in data.items():
        if name.endswith('.lean'):
            for m in re.findall(rb'^import\s+(\w+)',body,re.M):
                key = 'lean/'+m.decode()+'.lean'
                if m not in {b'Std',b'Lean',b'Init'} and key not in data:
                    raise ValueError((name,key))
    data['SHA256SUMS'] = ''.join(sha256(b).hexdigest()+'  '+n+'\n' for n,b in data.items()).encode()
    return data


def pack(data):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as archive:
        for name,body in data.items():
            info = tarfile.TarInfo(PREFIX+name)
            info.mtime = EPOCH
            info.mode = 0o755 if name.endswith('.sh') else 0o644
            info.size = len(body)
            archive.addfile(info,io.BytesIO(body))
    compressed = io.BytesIO()
    with gzip.GzipFile(filename='',mode='wb',fileobj=compressed,mtime=EPOCH) as z:
        z.write(buf.getvalue())
    result = compressed.getvalue()
    with tarfile.open(fileobj=io.BytesIO(result),mode='r:gz') as archive:
        if archive.getnames()!=[PREFIX+name for name in data]:
            raise ValueError('archive membership changed')
        for entry in archive:
            if not entry.isfile() or archive.extractfile(entry).read()!=data[entry.name[len(PREFIX):]]:
                raise ValueError('content changed at '+entry.name)
    return result


if __name__=='__main__':
    data = collect()
    result = pack(data)
    if '--check' in sys.argv:
        if result != OUTPUT.read_bytes():
            raise ValueError('archive differs')
    else:
        OUTPUT.write_bytes(result)
    print('Verified all',len(data),'members of',OUTPUT.name)
    print(sha256(result).hexdigest(),OUTPUT.name)
