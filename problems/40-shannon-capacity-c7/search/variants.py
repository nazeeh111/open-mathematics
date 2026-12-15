"""Reconstruct alternate physical books and choose their occurrences.

Run after roles.py. Individual cuts are cached by input and executable.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess
from finalize import source,export,load_file,fingerprint
from roles import place, forward
from refine import read,factor,expand,encode,side
from verify import P,SEED,turn,Grammar,book_counts,check,root_floor
from replay import compress


def ordinary_cut(code, engine, directory, width, price):
    key=str(width)
    x=set(SEED[1]+SEED[2]+SEED[3])
    stored=factor(i for i in range(P) if turn(i) in x)
    check(len(stored)==367, 'seed union')
    a=source(code,key)
    b=[(stored,)*width]
    files=[engine,Path(__file__),Path(__file__).with_name('finalize.py')]
    version=sha256(b''.join(file.read_bytes() for file in files)).hexdigest()
    work=directory/fingerprint([a,b,price,version])
    work.mkdir(exist_ok=True,parents=True)
    cache=work/'best.json.gz'
    if not cache.exists():
        export(work/'sides',a,b)
        with (work/'sides').open() as inp,(work/'steps.log').open('w') as log:
            subprocess.run([str(engine),str(work/'mix'),'7',str(price),'40000','60000','1000000'],
                           stdin=inp,stdout=log,stderr=log,check=True)
        final=max(work.glob('mix.*.cut'),key=lambda p:int(p.name.split('.')[1]))
        data=load_file(final,key)
        compress(work/'partial.gz',data)
        (work/'partial.gz').replace(cache)
    data=read(cache)
    result=source(data,key)
    actual=book_counts(list(map(factor,data['factors'])),data['books'][key],width)
    check(actual==side(result),'alternative counts')
    print('alternative',width,len(result),actual,flush=True)
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('switched',type=Path)
    p.add_argument('engine',type=Path)
    p.add_argument('work',type=Path)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    data=read(args.switched)
    check(data.get('switches') and 'variants' not in data,'expected switched code')
    source_books=expand(data)
    sides={'2':(134753,27512)}
    sides.update({k:side(v) for k,v in source_books.items()})
    start=Grammar(sides,data['switches'])
    check(start.mass==int(data['M']),'wrong input count')
    new={str(k)+',alt':ordinary_cut(data,args.engine.resolve(),args.work,k,price)
         for k,price in [(3,18874601),(4,15878019)]}
    counts={k:side(rows) for k,rows in new.items()}
    whole=place(sides,data['switches'],counts)
    intermediate=Grammar({**sides,**counts},data['switches'],whole)
    print('whole components',root_floor(intermediate.mass),flush=True)
    variants=forward(sides,data['switches'],counts)
    links=[[name.split(',')[0],name] for name in sorted(variants)]
    g=Grammar({**sides,**counts},data['switches'],variants,links)
    check(g.mass>intermediate.mass>start.mass,'directed placement gain')
    check(set(variants)==set(new) and g.mass>start.mass,'no total increase')
    output=encode({**source_books,**new})
    output.update(switches=data['switches'],variants=variants,links=links,M=str(g.mass),lower=root_floor(g.mass))
    compress(args.output,output)
    print('candidate',output['lower'],flush=True)


if __name__=='__main__':
    main()
