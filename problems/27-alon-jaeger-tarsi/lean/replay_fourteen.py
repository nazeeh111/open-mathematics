"""Kernel-check the order-fourteen integer certificate in independently reusable pieces.

Usage: python3 replay_fourteen.py /path/to/lean BUILD_DIR [JOBS]
Place FourteenBase.lean, FourteenWeights.lean and parts14.json beside this
script. Put the directory containing the earlier SplitCertificate.olean and
SplitWeights.olean on LEAN_PATH. The JSON supplies candidate intermediate
values; each individual equality is proved by Lean's kernel via rfl.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
out = Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True)
lean = shutil.which(sys.argv[1])
if not lean:
    raise SystemExit('Lean executable missing')
lean = str(Path(lean).resolve())
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join(filter(None,[str(out),str(here),env.get('LEAN_PATH')]))
jobs = int(sys.argv[3]) if len(sys.argv)>3 else 1

def compile_file(name, source):
    (out/f'{name}.lean').write_text(source)
    subprocess.run([lean,'-DwarningAsError=true','-s','65536','-o',f'{name}.olean',f'{name}.lean'],
                   cwd=out,env=env,check=True)

compile_file('FourteenTable',(here/'FourteenTable.lean').read_text())
compile_file('FourteenWeights',(here/'FourteenWeights.lean').read_text())
compile_file('FourteenBase',(here/'FourteenBase.lean').read_text())
values=json.loads((here/'parts14.json').read_text())
if len(values)!=45 or any(type(x) is not int for x in values):
    raise ValueError('Expected 30 weight rows and 15 profile sums')

def check_part(i):
    term = f'rowBound {i//15} {i%15}' if i<30 else f'profile {i-30}'
    source = f"""import FourteenBase
set_option maxRecDepth 100000
set_option maxHeartbeats 90000000
namespace AJTFourteen
theorem part{i} : {term} = {values[i]} := by rfl
end AJTFourteen
"""
    compile_file(f'FourteenPart{i}',source)
    print(f'Kernel verified {term} = {values[i]}',flush=True)

# Start expensive sectors and early weight rows together when multiple jobs
# were explicitly requested. The final declaration imports all 45 proofs.
order=list(range(45))
if jobs>1:
    order[0],order[30]=order[30],order[0]
with ThreadPoolExecutor(max_workers=jobs) as workers:
    list(workers.map(check_part,order))

def fold(terms,terminator,combine):
    result=terminator
    for term in reversed(terms):
        result=combine(term,result)
    return result

def expansion(terms):
    return fold(terms,'0',lambda a,b:f'({a} + {b})')

def equality(start,end):
    return fold([f'part{i}' for i in range(start,end)],'(rfl : (0:Int) = 0)',
                lambda a,b:f'(addParts {a}\n      {b})')

rows=expansion([f'f {k} {i}' for k in range(2) for i in range(15)])
shapes=expansion([f'g {i}' for i in range(15)])
imports=''.join(f'import FourteenPart{i}\n' for i in range(45))
join=imports+f"""
namespace AJTFourteen
private theorem expandTotal (f : Nat → Nat → Int) (g : Nat → Int) :
    ((List.range 2).flatMap fun k => (List.range 15).map (f k)).sum +
      ((List.range 15).map g).sum = {rows} + {shapes} := by rfl

private theorem addParts {{a b c d : Int}} (h : a=b) (g : c=d) : a+c=b+d := by rw [h,g]

theorem cert14 : total = lower14 := by
  have h := addParts {equality(0,30)} {equality(30,45)}
  exact (expandTotal rowBound profile).trans h

#print axioms cert14
end AJTFourteen
"""
compile_file('FourteenJoin',join)
