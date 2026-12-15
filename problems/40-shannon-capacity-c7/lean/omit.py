"""Generate supplemental wide-column hints, never used as proof assumptions."""
import sys
from pathlib import Path
from io import StringIO
import json, gzip, subprocess

from generate import read, plan_id, check, DATA

def compute(engine,doc,key):
    numbers={}
    rows=[[numbers.setdefault(x,len(numbers)) for x in r] for r in doc['books'][key]]
    n=len(rows)
    text=StringIO()
    print(len(rows[0]),n,len(numbers),file=text)
    for x in numbers:
        f=doc['factors'][x]
        print(len(f),*f,file=text)
    for r in rows:print(*r,file=text)
    result=subprocess.run([engine],input=text.getvalue(),capture_output=True,text=True,check=True)
    lines=iter(result.stdout.splitlines())
    cols=list(zip(*rows,strict=True))
    plan=[[list(map(int,next(lines).split())) for _ in range(len(set(col)))] for col in cols]
    check(next(lines,None) is None,'leftover labels')
    print(key,n,len(numbers),[sum(map(len,a)) for a in plan],flush=True)
    return {'id':plan_id(cols),'assign':plan}

if __name__=='__main__':
    engine,source,out,*keys=sys.argv[1:]
    doc=read(source)
    hints={k:compute(engine,doc,k) for k in keys}
    Path(out).write_bytes(gzip.compress(json.dumps(hints,separators=(',',':')).encode(),mtime=0))
