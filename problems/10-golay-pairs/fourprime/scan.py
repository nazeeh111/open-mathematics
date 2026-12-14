"""Record and verify complete runs at 4p. The executable must be built from
the specified implementation. Files are installed only after parsing a
successful exit. Use separate directories for independent implementations."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError("do not disable assertions")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def chunks(p):
    assert p in (5,13,29,37,41,53,61)
    step = 1<<22
    stop = 1<<(p//2)
    for first in range(0,stop,step):
        yield p,max(1,first),min(first+step,stop)


def parse(raw, key, solver):
    p,a,b = key
    lines = raw.decode('ascii').splitlines()
    tail = lines.pop().split()
    assert tail[0]=='counts'
    pp,aa,bb,kept,count,*hist = map(int,tail[1:])
    assert key==(pp,aa,bb) and count==len(lines)
    assert all(n>=0 for n in hist)
    if solver=='solve':
        assert len(hist)==p and sum(hist)==b-a
    else:
        assert solver=='factor' and sum(hist)==b-a
    rows=[]
    for line in lines:
        name,u,v=line.split()
        code,x=int(u),int(v,16)
        assert name=='pair' and a<=code<b and 0<=x<1<<(2*p) and x%2==0
        rows.append((code,x))
    assert kept==len(set(u for u,_ in rows)) and len(set(rows))==len(rows)
    return hist,sorted(rows)


def location(directory,key):
    p,a,_=key
    return directory/f'{p}-{a:010}.txt'


def run(args):
    binary=args.binary.resolve()
    project=Path(__file__).resolve().parent
    source=project/f'{args.solver}.cpp'
    d=args.directory
    d.mkdir(parents=True,exist_ok=True)
    signature=f'{args.solver} {digest(source)} {digest(binary)}\n'
    record=d/'inputs'
    if record.exists():
        assert signature==record.read_text()
    else:
        assert not any(d.iterdir())
        record.write_text(signature)

    def process(key):
        target=location(d,key)
        if target.exists():
            parse(target.read_bytes(),key,args.solver)
            return
        result=subprocess.run([str(binary),*map(str,key)],capture_output=True)
        if result.stderr:
            print(key,result.stderr.decode(),flush=True)
        result.check_returncode()
        _,rows=parse(result.stdout,key,args.solver)
        partial=target.with_suffix('.tmp')
        partial.write_bytes(result.stdout)
        partial.replace(target)
        print(key,len(rows),flush=True)
    jobs=[c for p in args.primes for c in chunks(p)]
    assert len(set(jobs))==len(jobs)
    with ThreadPoolExecutor(args.jobs) as ex:
        for _ in ex.map(process,jobs):
            pass
    assert signature==f'{args.solver} {digest(source)} {digest(binary)}\n'
    print('completed',len(jobs),'intervals',flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('solver',choices=['solve','factor'])
    cli.add_argument('binary',type=Path)
    cli.add_argument('directory',type=Path)
    cli.add_argument('primes',nargs='+',type=int)
    cli.add_argument('--jobs',default=1,type=int)
    run(cli.parse_args())
