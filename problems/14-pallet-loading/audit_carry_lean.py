"""Reproduce independent layer counts and decisions on a small finite test set.

Small systems use direct enumeration of all unsigned inputs. Large systems
use integer elimination or explicit witnesses. Run after lake build in lean/.
"""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from hashlib import sha256

root=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("run with assertions enabled")
tmp = TemporaryDirectory()
generated=Path(tmp.name)/"IndependentCases.lean"
checks=[]

def brute(n,rows,rhs,b):
    modulus=1<<b
    rhs_low=[(1 if t>=0 else -1)*(abs(t)%modulus) for t in rhs]
    carries=set()
    exact=0
    for x in product(range(modulus),repeat=n):
        value=[sum(coef*x[j] for j,coef in row) for row in rows]
        exact+=int(value==rhs)
        error=[v-r for v,r in zip(value,rhs_low)]
        if all(e%modulus==0 for e in error):
            carries.add(tuple(e//modulus for e in error))
    return (bool(exact), (0,)*len(rhs) in carries, len(carries))

def small(n,rows,rhs,b):
    checks.append((n,rows,rhs,b,brute(n,rows,rhs,b),False))

def known(n,rows,rhs,b,expected):
    assert all(abs(y)<1<<b for y in rhs)
    checks.append((n,rows,rhs,b,(expected,expected,None),True))

for b in (0,1,2,3):
    small(0,[],[],b)
    small(0,[[]],[0],b)
    small(1,[[]],[-(1<<b)],b)
    small(1,[[(0,1),(0,2)]],[3*((1<<b)-1)],b)
    small(2,[[(0,-3),(1,2)],[(1,-1),(0,-1)]],[-3,-1],b)
    small(2,[[(0,1),(0,-1),(1,0)]],[0],b)
    small(2,[[(0,-4),(1,-2)]],[-6],b)
    small(2,[[(0,1),(1,-1)],[(1,-1),(0,1)]],[1,2],b)
    small(3,[[(0,-2),(2,1)],[(1,3),(2,-2)]],[-1,1],b)
    small(3,[[(0,-1),(1,1),(2,1)]],[2],b)

for b in (65,127,256,521):
    a=1<<(b-1)
    rows=[[(0,1),(1,-1)],[(0,1),(1,1)]]
    for r,s in [(-a+2,a+4),(-a+1,a+4),(-a,a-2),(a-2,a+2)]:
        yes=all(0<=k<2*(1<<b) and k%2==0 for k in (s+r,s-r))
        known(2,rows,[r,s],b,yes)
    # The right side is a negative odd integer and cannot be twice anything.
    known(1,[[(0,-2)]],[-a-1],b,False)
    known(1,[[(0,-1)]],[-(1<<b)+1],b,True)

def command(i,n,rows,rhs,b):
    matrix=str(rows).replace(' ','')
    src=f'''private def a{i} : Sparse {len(rows)} {n} := fun i =>
  ({matrix} : List (Row {n})).getD i.val []
private def b{i} : State {len(rows)} := fun i =>
  ({str(rhs)} : List ℤ).getD i.val 0
#eval observe {i} a{i} b{i} {b}
'''
    return src
lean="""import DigitCarry
open PalletLoading.DigitCarry
private def observe {m n : ℕ} (id : ℕ) (A : Sparse m n) (r : State m) (b : ℕ) : IO Unit := do
  let S := reachable A r b
  let actual := solve A r b
  let endZero := accept A r b
  IO.println s!"{id} {actual} {endZero} {S.card}"
"""
lean+=''.join(command(i,n,rows,rhs,b) for i,(n,rows,rhs,b,_,_) in enumerate(checks))
with generated.open('x') as file:file.write(lean)
try:
    result=run(['lake','env','lean','-j1','-DwarningAsError=true',str(generated)],cwd=root/'lean',text=True,capture_output=True)
    if result.returncode:
        print(result.stdout[-5000:],result.stderr[-2500:])
        raise RuntimeError('Lean execution failed')
    lines=result.stdout.strip().splitlines()
    assert len(lines)==len(checks),result.stdout
    seen=set()
    for line in lines:
        num,solved,zero,count=line.split()
        i=int(num)
        assert i not in seen
        seen.add(i)
        n,rows,rhs,b,(e,z,k),large=checks[i]
        assert solved==str(e).lower() and zero==str(z).lower(),(i,line,checks[i])
        assert k is None or int(count)==k,(i,line,k)
        R=max((sum(abs(a) for _,a in row) for row in rows),default=0)
        assert int(count)<=(2*R+3)**len(rows)
    print('PASS',len(seen),'Lean and Python comparisons')
    print('direct brute force',sum(not c[-1] for c in checks),'systems, checking both acceptance tests and exact terminal cardinalities')
    print('integer elimination or explicit witness',sum(c[-1] for c in checks),'systems up to',max(c[3] for c in checks),'bits')
    print('out-of-range right sides with distinct decisions',sum(c[4][0]!=c[4][1] for c in checks))
    print('generated source sha256',sha256(lean.encode()).hexdigest())
    print('Lean observations sha256',sha256(result.stdout.encode()).hexdigest())
finally:
    tmp.cleanup()
