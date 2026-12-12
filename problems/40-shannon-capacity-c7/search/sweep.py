"""Run the multi-point search one width at a time with content-keyed checkpoints."""
import json
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from export import write_book
from batch import improve
from refine import encode, expand, side
from verify import check, read, book_counts, factor
from replay import compress


def key_of(exe,budget):
    root=Path(__file__).resolve().parent
    names=[root/name for name in ('batch.py','refine.py','export.py','sweep.py')]
    return sha256(b''.join(p.read_bytes() for p in [exe,*names])+str(budget).encode()).hexdigest()


def run(rows,exe,directory,rounds,budget=8000,limit=2048):
    directory.mkdir(parents=True,exist_ok=True)
    key=str(len(rows[0]))
    engine=key_of(exe,budget)
    for step in range(rounds):
        state=encode({key:rows})
        sign=sha256(engine.encode()+json.dumps(state).encode()).hexdigest()
        prefix=directory/(key+'-'+sign)
        path=prefix.with_suffix('.json.gz')
        if path.exists():
            obj=read(path)
            if obj.get('unchanged'):
                break
            rows=expand(obj)[key]
            continue
        data=prefix.with_suffix('.txt')
        with data.open('w') as stream:
            write_book(stream,state,key)
        moves=[]
        parts=directory/(prefix.name+'-rows')
        parts.mkdir(exist_ok=True)
        for lo in range(0,len(rows),limit):
            hi=min(lo+limit,len(rows))
            output=parts/f'{lo}-{hi}.moves'
            if not output.is_file():
                tmp=output.with_suffix('.pending')
                with data.open() as inp,tmp.open('w') as out,output.with_suffix('.log').open('w') as log:
                    subprocess.run([str(exe),str(budget),str(lo),str(hi)],
                                   stdin=inp,stdout=out,stderr=log,check=True)
                tmp.replace(output)
            moves.extend(output.read_text().splitlines())
        if not moves:
            print(key,step+1,'no proposal',sign,flush=True)
            compress(path,{'unchanged':True})
            break
        new,count=improve(rows,moves)
        j,q=side(rows)
        a,b=side(new)
        check(28*(a-j)+(b-q)>0,'batch gain')
        out=encode({key:new})
        actual=book_counts(list(map(factor,out['factors'])),out['books'][key],int(key))
        check(actual==(a,b),'bad count')
        print(key,step+1,len(rows),len(new),count,(a-j,b-q),sign,flush=True)
        compress(path,out)
        rows=new
    return rows


if __name__=='__main__':
    exe,dest,rounds,*sources=sys.argv[1:]
    home=Path(dest)
    for arg in sources:
        p,key=arg.rsplit(':',1)
        doc=read(p)
        src=expand({'books':{key:doc['books'][key]},'factors':doc['factors']})[key]
        result=run(src,Path(exe).resolve(),home,int(rounds))
        compress(home/(key+'.json.gz'),encode({key:result}))
        print('done',key,side(result),flush=True)
