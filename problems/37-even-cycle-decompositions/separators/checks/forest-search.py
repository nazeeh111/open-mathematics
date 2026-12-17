"""Restart by (triangle count, number of private vertices)."""
from pathlib import Path
import sys
from subprocess import run
from pool import HERE, compile_cpp, digest, write_atomic


CASES = [(4,10),(6,5),(6,7),(7,5),(8,4),(8,0),(9,0),(10,0),(12,0)]


def produce(path):
    src=HERE/'forests.cpp'
    inp=HERE/'regions.txt'
    root=path/('forests-'+digest(src)[:16]+'-'+digest(inp)[:16])
    root.mkdir(parents=True,exist_ok=True)
    exe=compile_cpp(src,root)
    parts=[]
    for t,s in CASES:
        out=root/f'{t}-{s}.txt'
        if not out.exists():
            result=run([exe,str(t),str(s)],input=inp.read_bytes(),stdout=-1,check=True)
            write_atomic(out,result.stdout)
        parts.append(out.read_bytes())
    return b''.join(parts)


if __name__=='__main__':
    sys.stdout.buffer.write(produce(Path(sys.argv[1]).resolve()))
