"""Exercise the rejection paths of the two coverage scripts and the spline verifier.

Use the output directory of a complete primary replay. No archived data or
input is altered. The test inputs are retained in a fresh subdirectory.
The deliberately coarse comparison is a valid format that
fails the required margin.
"""
from pathlib import Path
from subprocess import run
import sys
from tempfile import mkdtemp

if not __debug__:
    raise SystemExit("enable assertions")

folder=Path(__file__).resolve().parents[1]/'anc'
out=Path(sys.argv[1]).resolve()
interpreter=[sys.executable,'-I','-B']
def fail(command,expected,source=None):
    p=run(command,input=source,capture_output=True,cwd=folder,text=True)
    if p.returncode!=1 or expected not in p.stderr:
        raise AssertionError((command,p.returncode,p.stdout,p.stderr))
    print('Rejected',expected,Path(command[-1]).name)
def ascii_rows(name):
    return (out/name).read_text().splitlines()

def check(dest):
    for checker,name in [('cover.py','rows.txt'), ('check_bands.py','regions.txt')]:
        prog=interpreter+[checker]
        fixture=ascii_rows(name)
        run(prog+[out/name],cwd=folder,check=True)
        fail(interpreter+['-O',checker,out/name],'enable assertions')
        def reject(tag,lines):
            f=Path(dest)/(tag+'-'+name)
            f.write_text(''.join(s+'\n' for s in lines))
            fail(prog+[f],'AssertionError')
        reject('missing',fixture[:-1])
        reject('duplicate',fixture+[fixture[0]])
        x=fixture[0].split()
        if name=='rows.txt':
            x[2]=str(int(x[1])-int(x[3]))
        else:
            x[-1]=str(int(x[-1])+1)
        reject('wrong-bound',[' '.join(x)]+fixture[1:])
    prog=[out/'bands']
    fail(prog,'insufficient margin at row 1','S 1 4 3001 0 50 200 190 1 3 1000 55\n')
evidence=mkdtemp(prefix='mutations.',dir=out)
print('Negative test inputs', evidence)
check(evidence)
print('All nine negative controls rejected as expected')
