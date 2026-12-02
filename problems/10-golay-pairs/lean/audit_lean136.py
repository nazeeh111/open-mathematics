"""Independently match the numerals in all checked modules to the canonical sign archive."""
import argparse
from collections import Counter
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import tarfile

HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / "certificates/136-signs.tsv"
HEX = r"0x[0-9a-f]+"
PARITY = re.compile(rf"  \(({HEX}),({HEX}),\[[0-9,]+\]\),?")
MOD8 = re.compile(rf"theorem excluded : MajoritySigns.Excluded 136 ({HEX}) ({HEX}) ∧\s+"
                  rf"MajoritySigns.Excluded 136 ({HEX}) ({HEX}) :=")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pack(path, files):
    with path.open("wb") as stream, gzip.GzipFile(filename="",mode="wb",mtime=0,fileobj=stream) as gz:
        with tarfile.open(fileobj=gz,mode="w|") as tar:
            for name,data in sorted(files.items()):
                entry=tarfile.TarInfo(name)
                entry.size=len(data)
                entry.mtime=0
                tar.addfile(entry,io.BytesIO(data))


def audit(linear, quadratic, out):
    if not __debug__:
        raise ValueError("audit requires Python assertions enabled")
    expected={}
    with TABLE.open() as tab:
        for row in csv.DictReader(tab,delimiter='\t'):
            s,t=int(row["first_hex"],16),int(row["second_hex"],16)
            assert s<=t and (s,t) not in expected and not row["witness_rows"]
            expected[s,t]=row["status"]
    confirmed={}
    files={}
    provenance={}
    for label,directory in (("parity",linear),("mod8",quadratic)):
        raw=(directory/"verified.json").read_bytes()
        report=json.loads(raw)
        assert report["table_sha256"]==sha(TABLE.read_bytes())
        files[f"{label}/verified.json"]=raw
        names=[]
        for row in report["modules"]:
            name=row["module"]
            data=(directory/name).read_bytes()
            assert name not in names and sha(data)==row["source_sha256"]
            names.append(name)
            text=data.decode()
            axioms=row["kernel_axioms"]
            assert axioms.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]")
            assert (directory/Path(name).with_suffix(".log")).read_text().strip()==axioms
            assert "sorry" not in text and "native_decide" not in text
            if label=="parity":
                pre,tail=text.split("def cases : List (Nat × Nat × List Nat) := [\n")
                cases,_=tail.split("\n]\n",1)
                masks=[]
                for line in cases.splitlines():
                    match=PARITY.fullmatch(line)
                    assert match is not None, (name,line)
                    masks.append(tuple(sorted(int(x,16) for x in match.groups())))
            else:
                match=MOD8.search(text)
                assert match is not None,name
                s,t,t2,s2=map(lambda x:int(x,16),match.groups())
                assert (s,t)==(s2,t2) and s<=t
                masks=[(s,t)]
            for key in masks:
                assert key not in confirmed and expected[key]==label,(name,key)
                confirmed[key]=label
            files[f"{label}/{name}"]=data
        assert sorted(names)==sorted(p.name for p in directory.glob("*.lean"))
        assert report["checked"]==sum(x==label for x in confirmed.values())
        provenance[label]={k:v for k,v in report.items() if k!="modules"}
        provenance[label].update(modules=len(names),report_sha256=sha(raw))
    assert expected==confirmed
    archive=out/"136-kernel-modules.tar.gz"
    pack(archive,files)
    receipt={"lean":"4.19.0","canonical_table_sha256":sha(TABLE.read_bytes()),
             "checked_unordered_masks":len(confirmed),"both_orders":True,
             "status_counts":dict(Counter(confirmed.values())),"replays":provenance,
             "kernel_modules_archive_sha256":sha(archive.read_bytes()),
             "audit_sha256":sha(Path(__file__).read_bytes()),
             "source_note":"The parity run used PackedParity.lean from 5f8005a5b24d57ee005224a69108a52f7a0cae36. The modulo-eight build appends the public singleton-lag theorem to that exact source."}
    (out/"136-kernel-receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print(json.dumps(receipt,sort_keys=True))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("parity",type=Path)
    cli.add_argument("mod8",type=Path)
    cli.add_argument("output",type=Path)
    args=cli.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    audit(args.parity,args.mod8,args.output)
