"""Check the affine and period records. Optionally rebuild and traverse."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys
import argparse

ROOT = Path(__file__).resolve().parent
REC = ROOT/'records'


def run(*args,out=None):
    subprocess.run([str(x) for x in args], check=True, cwd=ROOT, stdout=out)


def py(*args):
    run(sys.executable, '-B', *args)


def command(folder, name, *args):
    p = folder/(name+'.log')
    with p.open('xb') as out:
        run(*args, out=out)
    return p.read_bytes()


def native(folder, mode):
    from replay import compile_binaries
    binaries = folder/'binaries'
    binaries.mkdir()
    compile_binaries(binaries, ['rows','columns'], True)
    py('audit/verify.py', REC, '--native', binaries)
    py('audit/carry_controls.py', REC, binaries)
    ordinary, period = folder/'ordinary', folder/'period'
    run(os.environ.get('CXX','c++'), '-std=c++17', '-Wall', '-Wextra', '-O3',
        'period.cpp', '-o', period)
    run(os.environ.get('CC','cc'), '-std=c11', '-Wall', '-Wextra', '-O3',
        'audit/ordinary.c', '-o', ordinary)
    assert command(folder,'control',ordinary,3,5,'controls') == (REC/'trial.txt').read_bytes()
    if mode=='small':
        limit=11
    else:
        limit=25
    wanted=7*((limit-1)//2)
    a=command(folder,'first',period,limit)
    b=command(folder,'second',ordinary,3,limit,'filtered')
    assert a.splitlines() == (REC/'periods.txt').read_bytes().splitlines()[:wanted]
    assert not any(line.startswith(b'survivor') for line in b.splitlines())
    flags=[line for line in b.splitlines() if line.startswith(b'f ')]
    assert flags == (REC/'ordinary.txt').read_bytes().splitlines()[:wanted]
    py('audit/period_check.py','--last',limit,folder/'first.log')
    if mode=='full':
        stops=[line for line in b.splitlines() if line.startswith(b'stop ')]
        assert stops == (REC/'checkpoints.txt').read_bytes().splitlines()
        py('replay.py','--portable','--rerun',folder/'arithmetic')


def main():
    if not __debug__:
        raise ValueError('Enable assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rerun',choices=('small','full'))
    args=parser.parse_args()
    py('replay.py')
    py('audit/verify.py',REC,'--logs')
    py('audit/small_controls.py')
    py('audit/transfer.py')
    py('audit/period_check.py','--self-test',REC/'periods.txt')
    if args.rerun:
        with TemporaryDirectory() as d:
            native(Path(d),args.rerun)
    print('Verified',args.rerun or 'saved records and controls')


if __name__=='__main__':
    main()
