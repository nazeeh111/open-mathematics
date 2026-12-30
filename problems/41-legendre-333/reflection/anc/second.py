"""Reproduce the comparison of all six lift counts using a second solver."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import argparse,subprocess
import check,inversion
if not __debug__:raise RuntimeError("Enable assertions.")

def format_row(line,rows):
    i,k,*f=map(int,line.split())
    t=f[:19]
    assert len(f)==20+3*f[19]
    by_total={}
    for a,b,r in zip(f[20::3],f[21::3],f[22::3]):
        by_total[a,b]=by_total.get((a,b),0)|(1<<(r-1))
    c,v=rows[i].split()[:2]
    d=int(c)+4*(v.count('2')-v.count('0'))
    assert d in (5,11)
    u=[i,d,k,len(by_total)]
    for (a,b),r in sorted(by_total.items()):u.extend([a,b,r])
    return ' '.join(map(str,u+t))

def parse(payload):
    for line in payload.splitlines():
        tag,i,d,k,a,b,c,f,m,j=line.split()
        assert tag=='done'
        yield list(map(int,(i,a,m,b,c,j,f)))

def digest(rows):
    return sha256(''.join(' '.join(map(str,r))+'\n' for r in sorted(rows)).encode()).hexdigest()

def compare(tasks,path,cache):
    rows=inversion.read_inputs()[0]
    exe=check.compile_one(path,'cyclic')
    stamp=(inversion.HERE/'cyclic.cpp').read_bytes()
    ans=[]
    for j in range(0,len(tasks),256):
        block=tasks[j:j+256]
        raw=''.join(format_row(s,rows)+'\n'for s in block).encode()
        f=cache/(sha256(stamp+raw).hexdigest()+'.cyc') if cache else None
        if f and f.exists():
            h,z=f.read_bytes().split(b'\n',1)
            assert h.decode()==sha256(raw+z).hexdigest()
        else:
            z=subprocess.check_output([exe],input=raw)
            if f:
                tmp=f.with_suffix('.new')
                tmp.write_bytes(sha256(raw+z).hexdigest().encode()+b'\n'+z)
                tmp.replace(f)
        got=list(parse(z.decode()))
        assert [w[0]for w in got]==[int(s.split()[0])for s in block]
        ans.extend(got)
    return ans

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path)
    p.add_argument('--workers',type=int,default=1)
    arg=p.parse_args()
    assert arg.workers>0
    tasks=inversion.run(arg.cache,None,arg.workers)
    with TemporaryDirectory()as d:
        left=check.verify_lifts(Path(d),tasks,arg.cache,arg.workers)
        right=compare(tasks,Path(d),arg.cache)
    assert left==right
    print(len(right),'inputs agree',digest(right))
if __name__=='__main__':main()
