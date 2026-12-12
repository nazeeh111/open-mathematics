"""Mix two side codes by an exact cut and restore every compatible word."""
from functools import cache
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

from refine import check, factor, encode, side, expand, read, save
from sweep import run as sweep
from reflect import source, motion, fingerprint
from verify import P, mask, turn, book_counts
from replay import compress


@cache
def colors():
    return [mask(turn(x)) for x in range(P)]


def export(path, a, b):
    library = {}
    x, y = ([[library.setdefault(points, len(library)) for points in r]
             for r in group] for group in (a, b))
    with path.open('w') as out:
        print(*colors(), file=out)
        print(len(x[0]), len(library), file=out)
        for f in library:
            print(len(f), *f, file=out)
        for part in x, y:
            print(len(part), file=out)
            for r in part:
                print(*r, file=out)


def load_file(path, key):
    with path.open() as stream:
        m,n,k=map(int,stream.readline().split())
        check(k==int(key), 'width')
        factors=[]
        for i in range(m):
            v,*f=map(int,stream.readline().split())
            check(v==len(f), 'incomplete factor')
            factors.append(f)
        rows=[list(map(int,stream.readline().split())) for _ in range(n)]
        check(all(len(r)==k for r in rows) and not stream.read().strip(),'bad cut')
        return dict(factors=factors,books={key:rows})


def alternative(doc,key,column,serial=31,offset=9804):
    a=source(doc,key)
    images={f:factor(motion(x,serial,offset)for x in f) for f in {s[column] for s in a}}
    return encode({key:[r[:column]+(images[r[column]],)+r[column+1:] for r in a]})


def cut(engine, path, key, left, right, depth=2, price=28, cap=45000):
    a,b=source(left,key),source(right,key)
    path.mkdir(parents=True,exist_ok=True)
    result=path/'best.json.gz'
    if not result.exists():
        export(path/'sides.txt',a,b)
        with (path/'sides.txt').open() as inp,(path/'run.log').open('w') as out:
            subprocess.run([str(engine),str(path/'m'),str(depth),str(price),
                            str(cap),str(cap*65//45)],stdin=inp,stdout=out,check=True)
        p=max(path.glob('m.*.cut'),key=lambda p:int(p.name.split('.')[1]))
        new=load_file(p,key)
        raw=source(new,key)
        val=lambda seq: sum(x*y for x,y in zip(side(seq),(price,1)))
        check(val(raw)>=max(val(a),val(b)), 'losing cut')
        compress(path/'tmp.gz',new)
        (path/'tmp.gz').replace(result)
    return read(result)


def identity(engine):
    here = Path(__file__).resolve().parent
    files = [engine, Path(__file__), here/'reflect.py', here/'refine.py',
             here.parent/'verify.py']
    return sha256(b''.join(p.read_bytes() for p in files)).hexdigest()


def series(engine, path, key, doc, instructions, price=28, cap=45000):
    ver=identity(engine)
    current=encode({key:source(doc,key)})
    previous=side(source(current,key))
    for step in instructions:
        j,depth,*args=step
        if isinstance(j,list):
            check(sorted(j)==list(range(int(key))) and not args,'permutation')
            other=encode({key:[tuple(row[i] for i in j) for row in source(current,key)]})
        else:
            other=alternative(current,key,j,*args)
        sign=fingerprint([ver,key,depth,price,cap,current,other])
        result=cut(engine,path/sign,key,current,other,depth,price,cap)
        value=side(source(result,key))
        delta=tuple(x-y for x,y in zip(value,previous))
        change=price*delta[0]+delta[1]
        print(key,step,len(result['books'][key]),delta,sign,flush=True)
        if change>0:
            current=result
            previous=value
    return current


def synchronized(engine, path, key, doc, action):
    """Select point occurrences together in a column or a pair of columns."""
    first=source(doc,key)
    group=encode({key:first})
    price=action.get('price',28)
    cap=action.get('atoms',165000)
    labels=action['columns']
    indices=[]
    for mark in labels:
        j,k=mark if isinstance(mark,list) else (mark,-1)
        check(0<=j<int(key) and -1<=k<int(key) and j!=k,'invalid pair')
        indices.append(str(j+10*(k+1)))
    check(len(indices)>0 and price>0 and cap>0,'invalid cut')
    sign=fingerprint([identity(engine),key,group,indices,price,cap])
    root=path/sign
    root.mkdir(parents=True,exist_ok=True)
    saved=root/'best.json.gz'
    if not saved.exists():
        with (root/'input').open('w') as dest:
            print(*colors(),file=dest)
            print(key,len(group['factors']),file=dest)
            for pts in group['factors']:
                print(len(pts),*pts,file=dest)
            print(len(first),file=dest)
            for r in group['books'][key]:
                print(*r,file=dest)
        with (root/'input').open() as inp,(root/'run.log').open('w') as out:
            subprocess.run([str(engine),'--columns',str(root/'m'),
                            str(price),str(cap),*indices],
                           stdin=inp,stdout=out,stderr=out,check=True)
        result=load_file(root/f'm.{len(indices)}.cut',key)
        compress(root/'tmp.gz',result)
        (root/'tmp.gz').replace(saved)
    result=read(saved)
    left=side(first)
    right=side(source(result,key))
    check(price*(right[0]-left[0])+(right[1]-left[1])>=0,'column score')
    print('columns',key,indices,len(result['books'][key]),right,sign,flush=True)
    return result


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base')
    parser.add_argument('cuts',type=Path)
    parser.add_argument('multi',type=Path)
    parser.add_argument('recipe')
    parser.add_argument('directory',type=Path)
    parser.add_argument('widths',nargs='*')
    args=parser.parse_args()
    original=read(args.base)
    result=expand(original)
    folder=args.directory
    folder.mkdir(parents=True,exist_ok=True)
    steps=read(args.recipe)
    for key in args.widths or steps:
        doc=encode({key:result[key]})
        for action in steps[key]:
            if 'columns' in action:
                doc=synchronized(args.cuts.resolve(),folder/'columns',key,doc,action)
            elif 'sweep' in action:
                rows=sweep(source(doc,key),args.multi.resolve(),folder/'passes',
                           action['sweep'],limit=action.get('range',2048))
                doc=encode({key:rows})
            else:
                doc=series(args.cuts.resolve(),folder/'cuts',key,doc,
                           action['moves'],action.get('price',28),action.get('cap',45000))
        rows=source(doc,key)
        val=book_counts(list(map(factor,doc['factors'])),doc['books'][key],int(key))
        check(val==side(rows),'side count')
        print('verified',key,len(rows),val,fingerprint(doc),flush=True)
        compress(folder/(key+'.json.gz'),doc)
        result[key]=rows
    if not args.widths:
        save(result,original,folder/'best.json.gz')


if __name__=='__main__':
    main()
