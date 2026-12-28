"""Local C++17 replay with optional resumable caches. No third-party Python packages."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading

if not __debug__:
    raise RuntimeError('disable Python optimization')

where = Path(__file__).resolve().parent
scratch = tempfile.TemporaryDirectory() if 'SEPARATION_CACHE' not in os.environ else None
cache = Path(scratch.name if scratch else os.environ['SEPARATION_CACHE']).resolve()
cache.mkdir(parents=True, exist_ok=True)
lock = threading.Lock()
programs = {}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def version(name):
    source = where / (name + '.cpp')
    headers = sorted(where.glob('*.hpp'))
    return digest(source.read_bytes()+b''.join(f.name.encode()+f.read_bytes() for f in headers))


def build(name):
    with lock:
        if name not in programs:
            source = where / (name + '.cpp')
            stamp = version(name)
            target = cache / (name + '-' + stamp[:16])
            with tempfile.NamedTemporaryFile(dir=cache, delete=False) as f:
                temp = Path(f.name)
            try:
                subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                                '-Wall', '-Wextra', str(source), '-o', str(temp)], check=True)
                temp.chmod(0o700)
                temp.replace(target)
            finally:
                temp.unlink(missing_ok=True)
            programs[name] = (target, stamp)
        return programs[name]


def run(name, *args, data=''):
    stamp = version(name)
    inputs = [digest(Path(v).read_bytes()) if isinstance(v,Path) else v for v in args]
    tag = digest(json.dumps([name, stamp, inputs, data]).encode())
    dst = cache / (name + '-' + tag + '.out')
    if not dst.exists():
        binary, current = build(name)
        assert stamp == current
        r = subprocess.run([binary, *map(str, args)], input=data.encode(), capture_output=True)
        if r.returncode:
            raise RuntimeError((name, args, r.returncode, r.stdout[-600:], r.stderr[-600:]))
        content = r.stdout
        with tempfile.NamedTemporaryFile(dir=cache, delete=False) as out:
            out.write(digest(tag.encode() + content).encode() + b'\n' + content)
        Path(out.name).replace(dst)
    checksum, result = dst.read_bytes().split(b'\n', 1)
    assert checksum.decode() == digest(tag.encode() + result)
    return result.decode()

def material(data):
    path = cache / ('input-' + digest(data.encode()))
    if not path.exists():
        with tempfile.NamedTemporaryFile(dir=cache, delete=False) as f:
            f.write(data.encode())
        Path(f.name).replace(path)
    assert path.read_text() == data
    return path
