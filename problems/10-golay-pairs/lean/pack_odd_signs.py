"""Package the exact Lean source modules, archive input and receipts from a finished replay."""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pack(work, target, require_complete=False):
    report_bytes=(work/"verified.json").read_bytes()
    report=json.loads(report_bytes)
    if require_complete and not report["enumeration_complete"]:
        raise ValueError("search coverage is partial")
    files={"verified.json":report_bytes}
    def checked(name, expected, keep=True):
        if name!=Path(name).name:
            raise ValueError(f"unexpected filename {name}")
        data=(work/name).read_bytes()
        if digest(data)!=expected:
            raise ValueError(f"digest mismatch for {name}")
        if keep:
            if name in files:
                raise ValueError(f"duplicate entry {name}")
            files[name]=data
        return data
    for proof in report["proofs"]:
        if proof["status"]=="unproved":
            raise ValueError("unsigned case in kernel packet")
        name=proof["source"]
        checked(name,proof["sha256"])
        log=checked(Path(name).with_suffix(".log").name,proof["log_sha256"])
        checked(Path(name).with_suffix(".olean").name,proof["olean_sha256"],keep=False)
        if log.decode().strip()!=proof["kernel_axioms"]:
            raise ValueError(f"axiom output mismatch for {name}")
    table=checked("archive-input.tsv",report["table_sha256"])
    if len(table.splitlines())!=report["ordered_rows"]: raise ValueError("archive row count mismatch")
    aggregate=report["aggregate_theorem"]
    if report["all_pairs_excluded"]:
        if aggregate is None:
            raise ValueError("missing archive-bound theorem")
        checked("ArchiveChecked.lean",aggregate["source_sha256"])
        checked("ArchiveChecked.olean",aggregate["olean_sha256"],keep=False)
        log=(work/"ArchiveChecked.log").read_bytes()
        if log.decode().strip()!=aggregate["kernel_axioms"]:
            raise ValueError("aggregate axiom report mismatch")
        files["ArchiveChecked.log"]=log
        if digest(table)!=aggregate["input_sha256"]:
            raise ValueError("packed archive input mismatch")
    elif all(p["status"]!="witness" for p in report["proofs"]):
        raise ValueError("missing positive result for mixed packet")
    target.parent.mkdir(exist_ok=True,parents=True)
    temporary=target.with_suffix(".partial")
    with temporary.open("wb") as dest, gzip.GzipFile(filename="",mode="wb",mtime=0,fileobj=dest) as gz:
        with tarfile.open(fileobj=gz,mode="w|") as tar:
            for name,data in sorted(files.items()):
                entry=tarfile.TarInfo(name)
                entry.size=len(data)
                tar.addfile(entry,io.BytesIO(data))
    temporary.replace(target)
    return {"length":report["length"],"ordered_rows":report["ordered_rows"],
            "canonical_pairs":report["canonical_pairs"],"status_counts":report["status_counts"],
            "proof_files":len(report["proofs"]),"enumeration_complete":report["enumeration_complete"],
            "table_sha256":report["table_sha256"],"report_sha256":digest(report_bytes),
            "archive_sha256":digest(target.read_bytes()),"aggregate":aggregate}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work",type=Path)
    cli.add_argument("output",type=Path)
    cli.add_argument("--require-complete",action="store_true")
    args=cli.parse_args()
    print(json.dumps(pack(args.work,args.output,args.require_complete),sort_keys=True))
