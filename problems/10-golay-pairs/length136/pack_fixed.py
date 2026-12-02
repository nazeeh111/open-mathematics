"""Build the compact high-degree transcript from a completed frozen run."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from run_fixed import HERE, digest, key, plan


def pack(work,target):
    complete=json.loads((work/"complete.json").read_text())
    assert complete["manifest_sha256"]==digest(work/"manifest.json")
    jobs=list(plan())
    assert complete["shards"]==len(jobs)
    raw=hashlib.sha256()
    tmp=target.with_suffix(".partial")
    with tmp.open("wb") as dest, gzip.GzipFile(filename="",mode="wb",fileobj=dest,mtime=0) as out:
        for job in sorted(jobs):
            path=work/(key(job)+".gz")
            info=json.loads(path.with_suffix(".json").read_text())
            assert info["sha256"]==digest(path) and info["job"]==list(job)
            with gzip.open(path,"rb") as f:
                while data:=f.read(1<<16):
                    out.write(data)
                    raw.update(data)
    tmp.replace(target)
    print(json.dumps({"shards":len(jobs),"archive_sha256":digest(target),"log_sha256":raw.hexdigest(),
                      "manifest_sha256":complete["manifest_sha256"]},sort_keys=True))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output",type=Path)
    cli.add_argument("--work",type=Path,default=HERE/".run/full-fixed136")
    args=cli.parse_args()
    pack(args.work,args.output)
