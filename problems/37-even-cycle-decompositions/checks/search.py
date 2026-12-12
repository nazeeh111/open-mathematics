#!/usr/bin/env python3
"""Optional regeneration. Shards are reusable only for identical inputs and sources."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
STORE = HERE / 'data'
BLOCK = 4096

def install(path, data):
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_bytes(data)
    tmp.replace(path)

def run(cmd, **args):
    return subprocess.run(cmd, check=True, **args)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='private checkpoint directory')
    parser.add_argument('--first', type=int, default=5)
    parser.add_argument('--last', type=int, default=15)
    a = parser.parse_args()
    if not 5 <= a.first <= a.last <= 15:
        parser.error('need 5 <= first <= last <= 15')
    sources = ['catalogue', 'certify', 'replay']
    identity = hashlib.sha256(Path(__file__).read_bytes())
    for name in sources:
        identity.update((HERE / (name+'.cpp')).read_bytes())
    with gzip.open(STORE / 'quartic.g6.gz','rb') as f:
        raw = b''.join(x for x in f if a.first <= x[0]-63 <= a.last)
    identity.update(raw)
    directory = a.directory.resolve() / identity.hexdigest()
    directory.mkdir(exist_ok=True, parents=True)
    print('Checkpoints', directory, flush=True)
    for name in sources:
        target = directory / name
        if not target.exists():
            tmp = target.with_suffix('.build')
            run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                 HERE / (name+'.cpp'), '-o', tmp])
            tmp.replace(target)
    names = directory / 'dict'
    names.mkdir(exist_ok=True)
    for n in range(a.first, a.last+1):
        f = names / (str(n)+'.txt')
        if not f.exists():
            install(f, run([directory / 'certify','--dictionary',str(n)],
                           stdout=subprocess.PIPE).stdout)
        if f.read_bytes() != (STORE / 'dict' / f.name).read_bytes():
            raise ValueError('unexpected dictionary')
    atoms = directory / 'atoms'
    if not atoms.exists():
        tmp = directory / 'atoms.stage'
        run([directory / 'catalogue', str(a.first), str(a.last), tmp], input=raw)
        tmp.replace(atoms)
    rows = atoms.read_bytes().splitlines(keepends=True)
    parts = []
    for start in range(0,len(rows),BLOCK):
        batch = rows[start:start+BLOCK]
        file = directory / ('batch-%07d' % start)
        proof = file.with_suffix('.proof')
        parts.append(proof)
        if not proof.exists():
            install(file, b''.join(batch))
            tmp = file.with_suffix('.progress')
            # An interrupted write can lose the last line. Preserve every
            # complete line with the right key, then check the whole batch.
            partial = tmp.read_bytes() if tmp.exists() else b''
            prefix = partial[:partial.rfind(b'\n')+1].splitlines(keepends=True)
            if [w.split()[0]+b'\n' for w in prefix] != batch[:len(prefix)]:
                raise ValueError('bad checkpoint keys')
            with tmp.open('ab') as f, file.with_suffix('.log').open('ab') as log:
                f.truncate(sum(map(len,prefix)))
                run([directory / 'certify'], input=b''.join(batch[len(prefix):]),
                    stdout=f, stderr=log)
            run([directory / 'replay', names, file, tmp])
            tmp.replace(proof)
        print('Verified through', start+len(batch), 'of', len(rows), flush=True)
    assembled = directory / 'atoms.proof'
    install(assembled, b''.join(p.read_bytes() for p in parts))
    print('Concatenated proofs in', assembled, flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())
