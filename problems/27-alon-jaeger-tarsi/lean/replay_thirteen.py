"""Kernel-check ThirteenDirect.lean one closed equality at a time.

Usage: python3 replay_thirteen.py /path/to/lean BUILD_DIR
Requires SplitCertificate.olean, SplitWeights.olean and ThirteenWeights.olean
beside this script or on LEAN_PATH.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
out = Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
lean = shutil.which(sys.argv[1])
if lean is None:
    raise SystemExit(f'Lean executable not found: {sys.argv[1]}')
lean = str(Path(lean).resolve())
source = (here / "ThirteenDirect.lean").read_text()
after_helper = source.index("private theorem step0")
totals = source.index("def total")
join = source.index("private theorem expandTotal")
steps = re.findall(r"private theorem step\d+[^\n]+ := by rfl", source)
assert len(steps) == 42
base = source[:after_helper].replace("private theorem add_eq", "theorem add_eq")
base += source[totals:join] + "end AJTThirteenKernel\n"
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(out),str(here),env.get("LEAN_PATH")]))
def check(name, text):
    (out/f"{name}.lean").write_text(text)
    subprocess.run([lean,"-DwarningAsError=true","-s","65536","-o",f"{name}.olean",f"{name}.lean"],
                   cwd=out, env=env, check=True)

check("ThirteenBase", base)
for i, step in enumerate(steps):
    check(f"ThirteenStep{i}", "import ThirteenBase\nset_option maxRecDepth 100000\n"
          "set_option maxHeartbeats 90000000\nnamespace AJTThirteenKernel\n"
          + step.replace("private theorem", "theorem") + "\nend AJTThirteenKernel\n")
    print(f"Verified {step[16:].split(' :=')[0]}", flush=True)
imports = "".join(f"import ThirteenStep{i}\n" for i in range(len(steps)))
check("ThirteenJoin", imports + "namespace AJTThirteenKernel\n" + source[join:])
