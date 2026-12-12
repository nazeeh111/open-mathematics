from pathlib import Path
from subprocess import run
from sys import executable
U=2**61
table={4:U}
for n in range(5,1801):
    table[n]=table[n-1]-(U+200*n*n-1)//(200*n*n)
def trial(omit=None,bad=None):
    out=Path('test-input')
    out.write_text(''.join(f'{n} {table[n]} {table[n]+int(n==bad)}\n' for n in range(5,1801) if n!=omit))
    p=run([executable,'-I','-B',str(Path(__file__).resolve().parents[1]/'combine.py'),str(out)],capture_output=True,text=True)
    assert (p.returncode==0)==(omit is None and bad is None)
    print('missing',omit,'violating',bad,'exit',p.returncode,(p.stderr or p.stdout).splitlines()[-1])
trial()
for n in [5,6,1800]:
    trial(bad=n)
trial(omit=1800)
