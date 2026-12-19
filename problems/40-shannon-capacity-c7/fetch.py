#!/usr/bin/env python3
"""Fetch only the public mathematical inputs listed in sources.json."""
import json
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

REMOTE = {
    "liu": ("devin-liu/c7-700-certificate",
            "3a124da150dbbc3b75146fc3fab955d67573aaf1"),
    "mira": ("Mira-Cult/math",
             "44be71fb362c08654b3280fdbece605ba0db4583"),
    "wright": ("d3lefts/d3lefts",
               "00a9c84cf18ef599bb3a0d493d9351b95eff1e3d"),
    "truth": ("tomato414941/truth-mines",
              "007efca4cef7f9f63221d57ec476a74ef0558c2a"),
    "du": ("math-optimization-problems/c9a-shannon-capacity-c7",
           "8c4eb007ceb146f6ef0273c01f67d755992d4402"),
    "dec7": ("zpsparks2026/falsifai-c7-shannon-capacity",
             "1445683bc145445cfd1bcb7753782479565e2a9e"),
    "sparks": ("zpsparks2026/falsifai-c7-shannon-capacity",
               "708730d9ba17032513c8e515c315d2201c7fe967"),
    "ahmed": ("mustafa-sec/shannon-capacity-c7",
              "312ee77f931dfef8236a60d63e6828c9f71e71d8"),
    "casey": ("Casey-allard/shannon",
              "e119eb3324cfb3046fa80fefa8bd13fee2d718dd"),
    "feng": ("kelvinfkr/tao-9a-certificate-20261207",
             "0cc9ad59538b87a8c089091a45f668d2ecd75fc8"),
    "lav": ("alexanderlvdi/verified-results",
            "c46e51b3626e2715a30a9e473239b3e1e921883b"),
}
PINS = json.loads(Path(__file__).with_name("sources.json").read_text())


def materialize(root, label, repo, rev, pins=PINS):
    missing = []
    for name, expected in pins.items():
        prefix, path = name.split("/",1)
        if prefix != label:
            continue
        dst = root/name
        if not dst.exists():
            missing.append((path, dst, expected))
        elif sha256(dst.read_bytes()).hexdigest()!=expected:
            raise ValueError(f"refusing to replace a different file at {dst}")
    if not missing:
        return
    mirror = root/".objects"/label
    mirror.mkdir(parents=True,exist_ok=True)
    git = ["git","-C",str(mirror)]
    if not (mirror/"HEAD").exists():
        subprocess.run(git+["init","--bare","--quiet"],check=True)
        subprocess.run(git+["remote","add","origin",f"https://github.com/{repo}.git"],check=True)
        subprocess.run(git+["config","remote.origin.promisor","true"],check=True)
        subprocess.run(git+["config","remote.origin.partialclonefilter","blob:none"],check=True)
    subprocess.run(git+["fetch","--filter=blob:none","--depth=1","origin",rev],check=True)
    for path, dst, digest in missing:
        body=subprocess.check_output(git+["show",rev+":"+path])
        if sha256(body).hexdigest()!=digest:
            raise ValueError(f"unexpected digest for {path}")
        dst.parent.mkdir(parents=True,exist_ok=True)
        with dst.open("xb") as stream:
            stream.write(body)


if __name__ == "__main__":
    for label,(repo,rev) in REMOTE.items():
        materialize(Path(sys.argv[1]),label,repo,rev)
    print(f"Ready. {len(PINS)} pinned inputs.")
