"""Sanity checks on both independent RUP checkers, including a real ribbon test."""
import io
import os
from pathlib import Path
import subprocess
import tempfile
import zipfile

from verify_ribbon import HERE, extract, unit_check, check
from ribbon_check import write_cnf


def main():
    with tempfile.TemporaryDirectory(prefix='test-rup-',dir=Path.cwd()) as scratch:
        d=Path(scratch)
        f=extract(d).short(5)
        cnf,proof,exe=d/'input.cnf',d/'input.lrat',d/'rup'
        write_cnf(f,cnf)
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O2','-Wall',
                        '-Wextra','-Werror',HERE/'rup.cpp','-o',exe],check=True)
        with zipfile.ZipFile(HERE/'ribbon-proofs.zip') as z:
            lines=z.read('cycle5.lrat').splitlines()
        final=lines[-1].split()[0]
        def check_pair(rows,valid):
            data=b'\n'.join(rows)+b'\n'
            proof.write_bytes(data)
            cpp=subprocess.run([exe,cnf,proof],capture_output=True)
            check(cpp.returncode==(0 if valid else 1), 'unexpected C++ return code')
            try:
                result=unit_check(f,io.BytesIO(data))
            except ValueError:
                check(not valid,'baseline failed in Python')
            else:
                check(valid and result==tuple(map(int,cpp.stdout.split())),'checker disagreement')
        check_pair(lines,True)
        check_pair(lines[:-1],False)
        check_pair(lines[:-1]+[final+b' 0 0'],False)
        check_pair(lines[:-1]+[final+b' 0 '+final+b' 0'],False)
        check_pair(lines[:-1]+[final+b' 0 -1 0'],False)
        print('Both checkers accepted cycle5 and rejected four damaged proofs.')


if __name__=='__main__':
    main()
