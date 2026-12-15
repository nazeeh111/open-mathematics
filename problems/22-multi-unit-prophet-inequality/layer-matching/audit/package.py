"""Create the self-contained source archive, with the two ancillary scripts."""
from io import BytesIO
from pathlib import Path
import gzip
import sys
import tarfile


def collect(root):
    inputs = ['layers.tex', 'anc/certify.py', 'anc/independent.py']
    return {name:(root/name).read_bytes() for name in inputs}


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
    if len(sys.argv) != 2:
        raise SystemExit('Expected an output archive')
    write(Path(sys.argv[1]), collect(root))
