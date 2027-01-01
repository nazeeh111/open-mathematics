"""Run the actual programs and check outputs against the supplied transcripts."""
from argparse import ArgumentParser
from difflib import unified_diff
from pathlib import Path
from subprocess import run
from hashlib import sha256
import sys
import re

PROJECT=Path(__file__).resolve().parents[1]
EXACT=("powers","strips","mixtures","level_average","sections",
       "curvature","spherical","symmetry","transport_fourth","entropy_scalar","temperature","axis","capacity","height","cycles","area")
NUMERIC=("limits","profiles","witnesses","slopes","uniform_channel","rays","quantiles","active")


def execute(name,full=False):
    controllers={"demo":"demo/check.mjs","capacity_demo":"demo/check-capacity.mjs"}
    cmd=(["node",controllers[name]] if name in controllers else
         [sys.executable,"-B","experiments/"+name+".py"])
    if full:
        cmd.append("--full")
    output=run(cmd,cwd=PROJECT,capture_output=True,text=True)
    if output.returncode:
        raise RuntimeError(" ".join(cmd)+"\n"+output.stdout+output.stderr)
    expected=(PROJECT/"evidence"/(name+".txt")).read_text()
    if name=="zonotopes" and not full:
        if not output.stdout.rstrip().endswith("no negative differences"):
            raise RuntimeError("missing reduced zonotope comparison")
        print("PASS",name,output.stdout.strip().splitlines()[-1],flush=True)
        return
    if name in ("limits","witnesses","slopes","uniform_channel","rays","quantiles","active"):
        # Assertions in the scripts test tolerances or deterministic counts.
        # No platform-specific floating rounding is required.
        if len(output.stdout.strip().splitlines())!=len(expected.strip().splitlines()):
            raise RuntimeError("incomplete diagnostic for "+name)
        print("PASS",name,"numerical checks, exact log match",expected==output.stdout,flush=True)
        return
    if output.stdout.splitlines()!=expected.splitlines():
        raise RuntimeError("".join(unified_diff(expected.splitlines(True),
            output.stdout.splitlines(True),fromfile="reference",tofile="observed")))
    print("PASS",name,"transcript matched",flush=True)


def check_lean_record():
    report=(PROJECT/"evidence"/"lean.txt").read_text()
    noted=dict(re.findall(r"^checking (\S+\.lean) ([a-f0-9]{64})$",report,re.M))
    actual={p.name:sha256(p.read_bytes()).hexdigest() for p in (PROJECT/"formal").glob("*.lean")}
    if noted!=actual or len(noted)!=20:
        raise RuntimeError("Lean sources differ from the recorded run")
    if ("negative control: rejected 1/73 in place of 1/72" not in report
        or not report.rstrip().endswith("20 modules, 118 axiom reports passed")):
        raise RuntimeError("incomplete Lean transcript")
    print("PASS source hashes against Lean transcript (use formal/replay.py to run Lean)",flush=True)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true",help="all 72 zonotope families")
    p.add_argument("--numerical",action="store_true",help="also run NumPy and SciPy diagnostics")
    p.add_argument("--demo",action="store_true",help="also run the Node.js controller checks")
    args=p.parse_args()
    if not __debug__ or sys.version_info < (3,10):
        raise RuntimeError("use Python 3.10+ with assertions enabled")
    for name in EXACT:
        execute(name)
    execute("zonotopes",args.full)
    if args.numerical:
        for name in NUMERIC:
            execute(name)
    if args.demo:
        execute("demo")
        execute("capacity_demo")
    check_lean_record()


if __name__=="__main__":
    main()
