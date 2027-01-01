"""Optional independent C++17 enumerations. Intermediate results are reusable."""
from pathlib import Path
from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory,NamedTemporaryFile
import json,subprocess,os
from audit import HERE,run,rotate,last111,rectangles
import joint,direct
if not __debug__:raise SystemExit("Enable assertions.")

def sha(b):return sha256(b).hexdigest()

def write(dst,b):
    with NamedTemporaryFile(dir=dst.parent,delete=False)as f:
        f.write(b)
    Path(f.name).replace(dst)

@cache
def build(name):
    src=HERE/(name+'.cpp')
    compiler=os.environ.get('CXX','c++')
    args=[compiler,'-std=c++17','-O3','-Wall','-Wextra']
    key=sha(src.read_bytes()+(HERE/'circle.hpp').read_bytes()+repr(args).encode())
    exe=folder/(name+'-'+key[:16])
    tmp=exe.with_suffix('.building')
    stamp=exe.with_suffix('.stamp')
    if not stamp.is_file():
        subprocess.run(args+[str(src),'-o',str(tmp)],check=True)
        tmp.replace(exe)
        write(stamp,(key+' '+sha(exe.read_bytes())).encode())
    digest=sha(exe.read_bytes())
    assert stamp.read_text()==key+' '+digest
    return exe,key+digest

def solve(name,args=(),inp=b''):
    exe,key=build(name)
    digest=sha((key+repr(args)).encode()+inp)
    path=folder/(name+'-'+digest[:24]+'.txt')
    if path.is_file():
        a,b,r=path.read_bytes().split(b'\n',2)
        assert a.decode()==digest and b.decode()==sha(r)
    else:
        r=subprocess.check_output([str(exe),*map(str,args)],input=inp)
        write(path,digest.encode()+b'\n'+sha(r).encode()+b'\n'+r)
    return r.decode('ascii').splitlines()

def values(line,prefix):
    tag,*v=line.split()
    assert tag==prefix
    return list(map(int,v))

def as_input(rows):
    return ''.join(' '.join(map(str,row))+'\n'for row in rows).encode('ascii')

def margins(k):
    lines=solve('margin',(k,))
    assert values(lines[-1],'counts')==[k,*doc['margins'][k-1]]
    rows=[r for r in doc['families']if r[0]==k]
    assert sorted(values(t,'margin')for t in lines[:-1])==sorted([i,*z,*x]for i,z,x in rows)
    other=solve('check_margin',(k,))
    assert values(other[-1],'done')==[k,doc['margins'][k-1][1],len(rows),0]
    assert sorted(rotate(values(t,'word'))for t in other[:-1])==sorted(rotate(x)for i,z,x in rows)

def projections(k):
    lines=[['case',j,sum(map(abs,z)),*z]for j,z in enumerate(inputs)if sum(map(abs,z))<=k]
    data=as_input(lines)
    out=solve('project',(0,k),data)
    records=[];totals=[]
    for row in out:
        if row.startswith('row '):
            totals.append(values(row,'row'))
        else:
            i,n,r,*x=values(row,'keep')
            assert r==1 and len(x)==222
            records.append([i,n,x[:111],x[111:]])
    assert totals==doc['project'][:k+1]
    assert sorted(records)==[t for t in doc['entries']if t[1]<=k]
    last111(records,inputs)
    other=solve('check_project',(k,),data)
    assert [values(t,'row')for t in other]==doc['alternate'][:k+1]

def full_signs(g,k):
    a,=solve('signs',(g,k,k))
    j=4*(k-1)+g
    assert values(a,'full')==doc['signs'][j]
    *entries,b=solve('trace',(g,k))
    assert values(b,'trace')==doc['trace'][j]
    rows=[values(t,'keep')for t in entries]
    assert rows==[t for t in doc['remaining']if t[:2]==[g,k]]
    for r in rows:rectangles.terminal(r)

def paired(i):
    z,w=specs[i];s=z[1]
    assert (s,tuple(w))in cases
    a=solve('joint',inp=as_input(joint.tasks(i,(z,w))))
    b=solve('direct',inp=as_input(direct.configs(s,w)))
    assert [values(t,'check')for t in a]==doc['joint'][i][2]
    assert [values(t,'audit')for t in b]==doc['joint'][i][3]

def one(slot):
    name,args=slot
    globals()[name](*args)
    return slot

def execute(args):
    global doc,inputs,specs,cases,folder
    doc,inputs=run()
    specs=list(joint.plans());cases=set(direct.cases())
    if args.smoke:
        tasks=[('margins',(k,))for k in (1,4,5)]+[('projections',(5,))]
        tasks+=[('full_signs',(g,k))for k in (1,4)for g in range(4)]
        tasks+=[('paired',(i,))for i in (0,4)]
    elif args.all:
        tasks=[('margins',(k,))for k in range(1,9)]+[('projections',(8,))]
        tasks+=[('full_signs',(g,k))for k in range(1,9)for g in range(4)]
        tasks+=[('paired',(i,))for i in range(66)]
    elif args.margin:tasks=[('margins',(args.margin,))]
    elif args.projections:tasks=[('projections',(args.projections,))]
    elif args.signs:
        g,k=args.signs
        assert 0<=g<4 and 1<=k<=8
        tasks=[('full_signs',(g,k))]
    elif args.joint is not None:tasks=[('paired',(args.joint,))]
    else:return
    sources={'margins':['margin','check_margin'],'projections':['project','check_project'],
             'full_signs':['signs','trace'],'paired':['joint','direct']}
    names=sorted({s for t,_ in tasks for s in sources[t]})
    with TemporaryDirectory()as tmp:
        folder=Path(args.cache or tmp).resolve()
        folder.mkdir(parents=True,exist_ok=True)
        for n in names:build(n)
        with ThreadPoolExecutor(max_workers=args.workers)as pool:
            for i,result in enumerate(pool.map(one,tasks),1):
                print('Checked',i,'of',len(tasks),result,flush=True)

if __name__=='__main__':
    opt=ArgumentParser(description=__doc__)
    which=opt.add_mutually_exclusive_group()
    which.add_argument('--smoke',action='store_true')
    which.add_argument('--all',action='store_true')
    which.add_argument('--margin',type=int,choices=range(1,9))
    which.add_argument('--projections',type=int,choices=range(1,9))
    which.add_argument('--signs',nargs=2,metavar=('ACTION','COST'),type=int)
    which.add_argument('--joint',type=int,choices=range(66))
    opt.add_argument('--cache',type=Path)
    opt.add_argument('--workers',type=int,default=1)
    execute(opt.parse_args())
