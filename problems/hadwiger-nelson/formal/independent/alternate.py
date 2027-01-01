"""Run the paper's Python queries with the C++17 port of solver.rs."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from replay import read_archive, require, sha, BOOK, PAPER

TESTS=('unit','ribbon','pre','sixfold','lady','score')


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('steps',nargs='*',help=', '.join(TESTS)+' (default all)')
    args=a.parse_args()
    steps=args.steps or TESTS
    if not set(steps)<=set(TESTS):
        a.error('unknown test')
    files=read_archive()
    with tempfile.TemporaryDirectory(prefix='cpp-',dir=Path.cwd()) as td:
        base=Path(td)
        for name,data in files.items():
            if name.startswith(PAPER) and (name.endswith('.py') or name.endswith('/spines')):
                (base/Path(name).name).write_bytes(data)
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED='0')
        env.pop('PYTHONOPTIMIZE',None)
        subprocess.run([env.get('CXX','c++'),'-std=c++17','-O3','-fno-fast-math',
                        '-ffp-contract=off','-ftrapv','-Wall','-Wextra','-Werror',
                        HERE/'solver.cpp','-o',base/'solver'],check=True,cwd=base,env=env)
        for name in steps:
            cmd=[sys.executable,'-B','-u',name+'.py']
            if name=='score':
                with (base/'book').open('wb') as f:
                    subprocess.run(cmd,check=True,cwd=base,env=env,stdout=f)
                data=(base/'book').read_bytes()
                require(len(data)==10100346 and sha(data)==BOOK,'different book')
                print(len(data),sha(data),flush=True)
            else:
                subprocess.run(cmd,check=True,cwd=base,env=env)
            print('pass',name,flush=True)


if __name__=='__main__':
    main()
