"""Replay a length-136 canonical table's parity exclusions in the Lean 4 kernel."""
import argparse
import concurrent.futures
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from generate_sign_parity import parity_certificate

HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / "certificates/136-signs.tsv"
EXPECTED = "8d828163824a8e28ef506714411998439420a500c34a90612f23da20f58f143a"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_certificates():
    if digest(TABLE) != EXPECTED:
        raise ValueError("unexpected canonical table")
    placed = set()
    records = []
    with TABLE.open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            if row["status"] != "parity":
                continue
            a, b = (int(row[key], 16) for key in ("first_hex", "second_hex"))
            if (a, b) in placed or not a <= b:
                raise ValueError("duplicate or unordered masks")
            placed.add((a, b))
            choices = []
            for s,t in ((a,b),(b,a)):
                trace = parity_certificate(s,t,136)
                if trace:
                    choices.append((len(trace),s,t,trace))
            _,s,t,trace = min(choices)
            records.append((s,t,trace))
    if len(records) != 18496:
        raise ValueError("unexpected number of parity records")
    return records


def module(records, index):
    lines = [
        "import PackedParity", "", f"namespace Kernel136_{index}", "set_option Elab.async false",
        "set_option maxRecDepth 50000", "set_option maxHeartbeats 0", "",
        "def cases : List (Nat × Nat × List Nat) := [",
        ",\n".join(f"  (0x{s:x},0x{t:x},[{','.join(map(str,ks))}])" for s,t,ks in records),
        "]", "",
        "private theorem verified : cases.all (fun (s,t,ks) => PackedParity.check s t ks) = true := by decide +kernel",
        "",
        "theorem excluded (s t : Nat) (ks : List Nat) (h : (s,t,ks) ∈ cases) :",
        "    MajoritySigns.Excluded 136 s t ∧ MajoritySigns.Excluded 136 t s := by",
        "  have ok := List.all_eq_true.mp verified _ h",
        "  have bad := PackedParity.excludes s t ks ok",
        "  exact ⟨bad,MajoritySigns.swap _ _ _ bad⟩",
        "", "#print axioms excluded", f"end Kernel136_{index}", ""
    ]
    return "\n".join(lines)


def replay(records, work, lean, workers, width):
    work.mkdir(parents=True, exist_ok=True)
    paths = []
    for start in range(0,len(records),width):
        i = start // width
        src = work / f"Kernel136_{i}.lean"
        src.write_text(module(records[start:start+width], i))
        paths.append(src)
    env = dict(os.environ, LEAN_PATH=str(HERE))
    def compile_one(src):
        log = work / (src.stem + ".log")
        start = time.monotonic()
        with log.open("w") as stream:
            subprocess.run(lean + ["-j1", "-s", "65536", "-DwarningAsError=true", str(src)],
                           check=True, stdout=stream, stderr=subprocess.STDOUT, cwd=HERE, env=env)
        axioms = log.read_text().strip()
        if "depends on axioms: [propext, Classical.choice, Quot.sound]" not in axioms:
            raise ValueError(f"unexpected axiom report in {log}")
        result = {"module":src.name, "source_sha256":digest(src), "kernel_axioms":axioms}
        print(src.stem, round(time.monotonic()-start,1), flush=True)
        return result
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        verified = list(pool.map(compile_one, paths))
    return {"table_sha256":digest(TABLE), "checker_sha256":digest(HERE/"PackedParity.lean"),
            "script_sha256":digest(Path(__file__)), "checked":len(records),"width":width,
            "modules":verified}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work",type=Path)
    cli.add_argument("--jobs",type=int,default=2)
    cli.add_argument("--width",type=int,default=48)
    cli.add_argument("--lean",nargs="+",default=["lean"])
    args=cli.parse_args()
    if args.jobs<1 or args.width<1:
        cli.error("jobs and width must be positive")
    if not shutil.which(args.lean[0]):
        cli.error("Lean executable not found")
    report=replay(read_certificates(),args.work.resolve(),args.lean,args.jobs,args.width)
    (args.work/"verified.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Verified",report["checked"],"parity entries",flush=True)
