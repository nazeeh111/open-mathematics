"""Replay positive cycle certificates independently. No solver or network is used."""
from pathlib import Path
import argparse
import gzip
from hashlib import sha256
import os
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]/'checks'
CATALOGUE = BASE/'data'/'quartic.g6.gz'
WORDS = HERE/'endcycles.txt.gz'
RUN = HERE.parent/'.build'/'reader'
HEAD = 'order raw eligible rooted unrooted chords0 chords1 chords2 c4 c6 c8 c10 c12'
def key(*c):
    return sha256(b'|'.join(c)).hexdigest()

def build(name,source):
    cxx = os.environ.get('CXX','c++')
    flags = ['-std=c++17','-O3']
    tag = key(source.read_bytes(),str(flags).encode(),sp.check_output([cxx,'--version']))
    exe=RUN/(name+'-'+tag[:16])
    if not exe.is_file():
        tmp=Path(tempfile.mkdtemp(dir=RUN))/name
        sp.run([cxx,*flags,str(source),'-o',str(tmp)],check=True)
        tmp.rename(exe)
    return exe

def groups(data):
    ans={}
    for line in data.splitlines(keepends=True):
        ans.setdefault(line[0]-63,bytearray()).extend(line)
    return {n:bytes(b) for n,b in ans.items()}

def invoke(exe,part,w,p,valid=True):
    p.write_bytes(w)
    a=sp.run([exe,p],input=part,capture_output=True)
    if a.returncode!=(0 if valid else 1):raise RuntimeError((a.returncode,a.stderr[:500]))
    return a.stdout.strip()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--regenerate',action='store_true',help='repeat the producer for each enabled order')
    ap.add_argument('--mass',action='store_true',help='recheck the shared catalogue by labelled counts')
    ap.add_argument('--last',type=int,choices=range(8,16),default=15)
    args=ap.parse_args()
    RUN.mkdir(parents=True,exist_ok=True)
    rd=build('read',HERE/'replay.cpp')
    wd=Path(tempfile.mkdtemp(dir=RUN))
    data=gzip.decompress(CATALOGUE.read_bytes())
    words=gzip.decompress(WORDS.read_bytes())
    graphs=groups(data)
    witness=groups(words)
    if set(witness)!=set(range(8,16)) or set(graphs)!=set(range(5,16)):raise ValueError('orders')
    if args.mass:
        cat=build('mass',BASE/'catalogue.cpp')
        sp.run([cat,'5',str(args.last)],input=b''.join(graphs[n]for n in range(5,args.last+1)),check=True)
    if args.regenerate:
        gen=build('search',HERE/'choose.cpp')
    print(HEAD,flush=True)
    records=[]
    for n in range(8,args.last+1):
        rows,cert=graphs[n],witness[n]
        if args.regenerate:
            a=sp.run([gen,str(n),str(n)],input=rows,stdout=sp.PIPE,check=True)
            if a.stdout!=cert:raise RuntimeError(('different witnesses',n))
        tag=key(rd.read_bytes(),rows,cert)
        saved=RUN/(str(n)+'-'+tag+'.ok')
        if saved.exists():
            log=saved.read_bytes()
        else:
            log=invoke(rd,rows,cert,wd/'temp.txt')
            (wd/'ok').write_bytes(log)
            (wd/'ok').rename(saved)
        print(log.decode(),flush=True)
        records.append(log)
    parts=witness[8].splitlines(keepends=True)
    line=parts[0].split()
    old=line[2]
    bad=bytearray(old)
    bad[1]=bad[0]
    for x in (b''.join(parts[1:]),witness[8]+parts[0],witness[8].replace(old,bad,1),
              witness[8].replace(old,b'a'+old[1:],1)):
        invoke(rd,graphs[8],x,wd/'wrong.txt',False)
    print('Rejected omission, duplication, repeated vertex and use of root.')
    ref=HERE/'totals.txt'
    if ref.is_file() and ref.read_text().splitlines()[1:args.last-6]!=[z.decode()for z in records]:
        raise ValueError('receipt mismatch')

if __name__=='__main__':
    main()
