"""Check or regenerate the large examples one dimension at a time.

The default path verifies the saved lists against the centered modular
Vandermonde formula, without generating any blocks outside the lists.
With --rebuild, use a new directory or resume with --resume in that directory.
Resumption always checks the contents of completed records.
"""
from math import comb
from pathlib import Path
import argparse
import json

import compact
import kernel
from verify import need, verify, show

HERE = Path(__file__).resolve().parent
CASES = {16:31,20:41,24:53}


def source(m,p):
    need(p>=2*m-1 and p>=3 and all(p%i for i in range(2,p)),"prime")
    return {"rows":[[(pow(i,j,p)+p//2)%p-p//2 for j in range(m)]
                    for i in range(2*m-1)]}


def run(m,p,rebuild,resume,reference):
    a = source(m,p)
    n = 2*m-1
    dst = rebuild or HERE/"large"
    array = dst/f"mod-{m}.json"
    result = dst/f"list-{m}.json"
    if rebuild:
        dst.mkdir(exist_ok=True,parents=True)
        compact.save(a,array)
        if not (resume and result.exists()):
            answer = compact.solve(a,moves=0) if reference else kernel.solve(a)
            compact.save(answer,result)
    saved = json.loads(array.read_text())
    need(saved==a,"residue formula")
    record = json.loads(result.read_text())
    checked = verify(saved,record)
    need(checked["balanced"] and checked["fields"]==1,"exactly balanced list")
    need(checked["saving"]>0,"no saving")
    print("dimension",m,"prime",p,"blocks",comb(n,m),"listed",checked["distinct"],
          "bits >=",show(checked["saving"]),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild",type=Path)
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--dimension",type=int,choices=CASES)
    parser.add_argument("--reference",action="store_true",help="recompute each Gram matrix")
    opt = parser.parse_args()
    need(not opt.reference or opt.rebuild,"--reference requires --rebuild")
    need(not opt.resume or opt.rebuild,"resumption requires --rebuild")
    for m,p in CASES.items():
        if opt.dimension is None or m==opt.dimension:
            run(m,p,opt.rebuild,opt.resume,opt.reference)


if __name__=="__main__":
    main()
