"""Rebuild and replay the pinned joint project using its own Lean release.

Usage: python3 -B two-row/joint/reproduce.py CHECKOUT NEW_DIRECTORY [--prepare]
Use --prepare for the first run to fetch the manifest pins and Mathlib cache.
Otherwise the checkout must already contain the packages and their builds.
The fresh directory holds the test output, never the library sources.

The joint project's single-worker checks cap each Lean process at 2 GiB.
Some Linux builds exceed that limit. Use a larger 12 GiB ceiling for the
checker and its children here. Do not change any declaration, proof or
certificate. The order-file hash is the one in checks/classification.py.
"""
from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile

from compare_joint import HERE, definitions
from public_dependencies import packages, mathlib

ORDER_DIGEST = '71855456a17aad6aa82829f730cb568a3acf86578a6dc9658adc89b55ee730a3'
MODULES = ['Abstract','FastCorrectness','FastCost','HornCorrectness','NenwsGluing']
MEMORY = '-M12288'


def orders(repo):
    digest = sha256()
    cases = sorted((repo/'MapFolding'/'ThreeRows'/'Certificates').glob('*.ord'))
    for p in cases:
        digest.update(p.name.encode()+b'\0'+sha256(p.read_bytes()).digest())
    if not cases or digest.hexdigest()!=ORDER_DIGEST:
        raise ValueError('Order certificates changed')
    print(f'Verified the digest of {len(cases)} order certificates.',flush=True)


def reproduce(repo, out, prepare):
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    env.pop('LEAN_PATH', None)

    def run(*cmd, **kwargs):
        return subprocess.run(cmd,cwd=repo,env=env,check=True,**kwargs)

    definitions(repo)
    orders(repo)
    deps = packages(repo,prepare)
    roots = ['MapFolding.'+s for s in MODULES]
    version = run('lake','env','lean','--version',stdout=subprocess.PIPE,text=True).stdout
    print(version,flush=True)
    if 'version 4.37.0-rc2,' not in version:
        raise ValueError('Use the joint project’s lean-toolchain')
    out.mkdir(parents=True)
    if prepare:
        run('lake','exe','cache','get',*mathlib(repo,deps))

    # As in checks/build.py, temporary weak arguments preserve Lake's
    # normal build identity. No tracked file is opened for writing.
    with NamedTemporaryFile(dir=repo,prefix='lakefile-test-',suffix='.toml') as f:
        f.write(f'weakLeanArgs = ["{MEMORY}", "-j1"]\n'.encode())
        f.write((repo/'lakefile.toml').read_bytes())
        f.flush()
        run('lake','-f',Path(f.name).name,'--fail-fast','build',
            *['+'+m+':olean' for m in roots+['MapFolding.Horn']])
    orders(repo)
    lean = ['lake','env','lean','-j1',MEMORY]
    run(*lean,'checks/Classification.lean')
    run(*lean,'--run','checks/WorkedExample.lean')
    small = out/'small.txt'
    with small.open('w') as f:
        run(*lean,'--run','checks/Small.lean',stdout=f)
    for path in (repo/'checks'/'check_small.py', HERE/'compare_solver.py'):
        with small.open() as f:
            run(sys.executable,'-B',str(path),stdin=f)

    # The upstream driver starts four subprocesses at a hardcoded
    # limit. Raise just that argument in a temporary copy of the driver.
    before = (repo/'checks'/'Replay.lean').read_bytes()
    if before.count(b'"-M2048"')!=1:
        raise ValueError('Unexpected replay options')
    driver = out/'Replay.lean'
    driver.write_bytes(before.replace(b'"-M2048"',b'"-M12288"'))
    run(*lean,'--run',str(driver),*roots)
    run('git','diff','--exit-code','HEAD')
    print('Joint theorem and Horn solver replayed.',flush=True)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('joint',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--prepare',action='store_true')
    args = parser.parse_args()
    reproduce(args.joint.resolve(),args.output.resolve(),args.prepare)
