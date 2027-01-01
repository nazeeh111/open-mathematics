"""Replay the supplied Lean source from an empty output directory. Python 3.10+."""
from argparse import ArgumentParser
from contextlib import nullcontext
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
ORDER = ("Trap","TrapScale","Amplify","Witness","Slicing","TrapCheck","Acceptance",
         "Endpoint","Correlation","Powers","FinalCheck","Profile","Surplus","Mixture","Tilt","Quantile","Flat","Ray",
         "Flag","Variation")
NAMESPACES = {
    "TrapCheck":"TrapCheck", "Acceptance":"Acceptance", "FinalCheck":"FinalCheck",
    "Powers":"Slicing.Trap", "Correlation":"Slicing.Trap", "Endpoint":"Slicing.Endpoint",
    "Profile":"Slicing.Profile", "Surplus":"Slicing.Surplus", "Mixture":"Slicing.Mixture",
    "Tilt":"Slicing.Tilt", "Quantile":"Slicing.Quantile",
    "Flat":"Slicing.Flat", "Ray":"Slicing.Ray",
    "Flag":"Slicing.Flag", "Variation":"Slicing.Variation"
}
ALLOWED = {"propext","Classical.choice","Quot.sound"}
BAD = r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|sorryAx)\b"
CHECK = r"""
import TrapCheck
open MeasureTheory TrapCheck
-- Deliberately false denominator. This module must fail with a type mismatch.
example :
    (∫ X : Fin 2 → Fin 2 → ℝ, (Matrix.of fun i j => X j i).det ^ 2
      ∂Measure.pi (fun _ : Fin 2 => U 2)) = 1 / 73 := by
  exact two_dimensional_integral
"""


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def checked(name, source, log):
    require(not re.search(BAD,source),f"forbidden token in {name}")
    require(not re.search(r"error|warning|sorryAx",log),f"bad compiler diagnostic in {name}\n{log}")
    requests = re.findall(r"^#print axioms (\S+)",source,re.M)
    expected = {
        decl if decl.startswith("Slicing.") else NAMESPACES[name]+"."+decl
        for decl in requests
    }
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",log)
    require(len(requests)==len(rows)==len(expected),f"missing or duplicated axiom report in {name}")
    require(expected=={nm for nm,_ in rows},f"wrong report names in {name}")
    for nm,axioms in rows:
        used = set(map(str.strip,axioms.split(",")))
        require(used <= ALLOWED,f"{nm} unexpected axioms {used-ALLOWED}")
    return len(rows)


def source_hashes():
    return {f.name:sha256(f.read_bytes()).hexdigest() for f in sorted(HERE.glob("*.lean"))}


def shell(*cmd):
    return subprocess.check_output(cmd,cwd=HERE,text=True).strip()


def replay(packages,build=None):
    version = shell("lean","--version")
    pin = (HERE/"lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {pin}," in version,version)
    print(version,flush=True)
    manifest = json.loads((HERE/"lake-manifest.json").read_text())
    libs = []
    for p in manifest["packages"]:
        folder = packages/p["name"]
        rev = shell("git","-C",folder,"rev-parse","HEAD")
        require(rev==p["rev"],f"revision mismatch for {p['name']}")
        lib = folder/".lake"/"build"/"lib"/"lean"
        libs.append(str(lib))
        print(p["name"],rev,flush=True)
    require((packages/"mathlib"/".lake"/"build"/"lib"/"lean"/"Mathlib").is_dir(),
            "no mathlib cache found, run lake exe cache get first")
    initial = source_hashes()
    require(set(initial)=={n+".lean" for n in ORDER},"unaccounted Lean module")
    total = 0
    if build is not None:
        build = build.resolve()
        require(build.is_relative_to(HERE.parent),"build directory must be inside this project")
        build.mkdir(exist_ok=False)
    with (TemporaryDirectory(dir=HERE,prefix=".check-") if build is None else nullcontext(build)) as folder:
        out = Path(folder)
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([str(out),*libs])
        def lean(*args, stdin=None):
            return subprocess.run(["lean","-j1","-DwarningAsError=true",*args],
                                  cwd=HERE,env=env,text=True,input=stdin,
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        for n in ORDER:
            f = HERE/(n+".lean")
            target = out/(n+".olean")
            print("checking",f.name,initial[f.name],flush=True)
            result = lean("-o",str(target),f.name)
            require(result.returncode==0 and target.stat().st_size>0,result.stdout)
            total += checked(n,f.read_text(),result.stdout)
            if result.stdout:
                print(result.stdout.strip(),flush=True)
        neg = lean("--stdin",stdin=CHECK.lstrip())
        require(neg.returncode != 0 and "type mismatch" in neg.stdout.lower()
                and "73" in neg.stdout and "72" in neg.stdout,
                "negative control failed for the wrong reason\n"+neg.stdout)
        print("negative control: rejected 1/73 in place of 1/72")
    require(initial==source_hashes(),"sources changed during the build")
    require(total==118,"unexpected number of public axiom reports")
    print(f"{len(ORDER)} modules, {total} axiom reports passed")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--packages",type=Path,default=HERE/".lake"/"packages",
                        help="existing pinned packages directory, read only")
    parser.add_argument("--keep-build",type=Path,default=None,
                        help="save the checked modules in a new project directory")
    args = parser.parse_args()
    replay(args.packages.resolve(),args.keep_build)
