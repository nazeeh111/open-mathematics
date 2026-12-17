"""Build the reproducible source archive for the finite-support paper."""
from io import BytesIO
from pathlib import Path
import gzip
import sys
import tarfile


def collect(root):
    return {name: (root/name).read_bytes() for name in ['profiles.tex', 'anc/three.py']}


def write(path, files):
    with path.open('wb') as out:
        with gzip.GzipFile(filename='', mode='wb', fileobj=out, mtime=0) as gz:
            with tarfile.open(mode='w', fileobj=gz, format=tarfile.USTAR_FORMAT) as tar:
                for name, data in sorted(files.items()):
                    info = tarfile.TarInfo(name)
                    info.size, info.mtime = len(data), 1797508800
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
    if len(sys.argv) != 2:
        raise SystemExit('Expected one output archive path')
    write(Path(sys.argv[1]), collect(root))
