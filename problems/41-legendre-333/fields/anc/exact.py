"""Checks shared by the full sign searches on circles."""
from contextlib import contextmanager
from hashlib import sha256
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory, NamedTemporaryFile
import os
import subprocess

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

where = Path(__file__).resolve().parent


def digest(b):
    return sha256(b).hexdigest()


def chebyshev(x):
    p, q = 1, 10**6+2*x
    for _ in range(2, 167):
        p, q = q, 2*x*q-10**12*p
    return q


def cosines():
    path = where/'cosines.txt'
    if not path.exists():
        path = where.parents[1]/'evidence'/'cosines.txt'
    data = path.read_bytes().strip()+b'\n'
    cut, *c = map(int, data.split())
    assert cut == 25846028 == isqrt(668*10**12)+333
    assert len(c) == 333 and c[0] == 10**6 and c[1:] == c[:0:-1]
    last = c[0]
    for v in c[1:167]:
        assert -10**6 < v-1 < v+1 < last
        assert chebyshev(v-1)*chebyshev(v+1) < 0
        last = v-1
    return data


@contextmanager
def cache_root(path):
    if path:
        p = Path(path).resolve()
        p.mkdir(parents=True, exist_ok=True)
        yield p
    else:
        with TemporaryDirectory() as tmp:
            yield Path(tmp)


def build(cache, name):
    source = where/(name+'.cpp')
    opts = [os.environ.get('CXX', 'c++'), '-O3', '-std=c++17']
    tag = digest(source.read_bytes()+repr(opts).encode())
    out = cache/(name+'-'+tag[:20])
    if not out.exists():
        with NamedTemporaryFile(dir=cache, delete=False) as f:
            stage = Path(f.name)
        subprocess.run([*opts, source, '-o', stage], check=True)
        stage.replace(out)
    return out


def output(command, data):
    proc = subprocess.run(command, input=data, capture_output=True)
    if proc.returncode:
        raise RuntimeError((command, proc.returncode, proc.stderr[-500:]))
    return proc.stdout
