"""Rebuild the extensions of the first certificate, one side code at a time.

python3 -B search/derive.py FIRST C23 MULTI CHECKPOINT_DIR [WIDTH ...]
FIRST is the validated output of the single-point search from cycle 22.
C23 is the physical code produced by replay.py, with the original row order.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from refine import read, encode, expand, side, save, factor
from replay import compress
from verify import book_counts, check
from mix import Atlas
from transfers import Switch, PATHS
from sweep import run


HERE=Path(__file__).resolve().parent


def hash_inputs(values):
    return sha256(json.dumps(values,separators=(',',':')).encode()).hexdigest()


def component(obj,key):
    return expand({'factors':obj['factors'],'books':{key:obj['books'][key]}})[key]


def switch(before,key):
    atlas=Switch()
    rows=atlas.pack(before,key)
    for _ in range(3):
        gain=0
        for j in range(int(key)):
            for path in PATHS:
                rows,delta=atlas.alter(rows,j,*path)
                gain+=delta
        if not gain:
            break
    return atlas.unpack(rows)


def rearrange(rows,key,order,steps,prefix):
    check(sorted(order)==list(range(len(rows[0]))),'permutation')
    atlas=Atlas()
    left=atlas.pack(encode({key:rows}),key)
    right=[tuple(w[i] for i in order) for w in left]
    tmp=prefix/('permutation-'+''.join(map(str,order))+'.json.gz')
    return atlas.unpack(atlas.guided(left,right,steps,28,tmp,key))


def compile_one(first,second,exe,folder,key,through,nine):
    before=component(first,key)
    inputs=[encode({key:before})]
    if int(key)>=7:
        inputs.append(encode({key:component(second,key)}))
    digest=hash_inputs(inputs)
    work=folder/(key+'-'+digest)
    work.mkdir(parents=True,exist_ok=True)
    saved=work/'combined.json.gz'
    if saved.exists():
        selected=component(read(saved),key)
    else:
        if key=='3':
            selected=rearrange(before,key,(2,1,0),1,work)
        elif key=='4':
            selected=rearrange(before,key,(3,1,2,0),3,work)
            selected=rearrange(selected,key,(0,3,2,1),3,work)
        elif key=='5':
            selected=rearrange(before,key,(3,1,2,0,4),2,work)
        elif key=='6':
            rows=switch(inputs[0],key)
            selected=rearrange(rows,key,(4,1,2,3,0,5),2,work)
        else:
            atlas=Atlas()
            a,b=[atlas.pack(encode({key:run(component(src,key),exe,work/'pass',1)}),key)
                 for src in inputs]
            if key=='9':
                parts=atlas.guided(a,b,3,28,work/'refined.json.gz',key)
            else:
                parts=atlas.mix(a,b,5,24,28)
            selected=atlas.unpack(parts)
        compress(saved,encode({key:selected}))
    passes=nine if key=='9' else 4
    rows=run(selected,exe,work/'last',passes) if int(key)<=through else selected
    doc=encode({key:rows})
    j,q=book_counts(list(map(factor,doc['factors'])),doc['books'][key],int(key))
    check((j,q)==side(rows),'unverified counts')
    compress(work/(f'result-{through}-{passes}.json.gz'),doc)
    print('verified',key,len(rows),j,q,hash_inputs(doc),flush=True)
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first')
    parser.add_argument('cycle23')
    parser.add_argument('multi',type=Path)
    parser.add_argument('destination',type=Path)
    parser.add_argument('widths',nargs='*')
    parser.add_argument('--through',type=int,choices=range(2,10),default=9,
                        help='apply the final local passes up to this width')
    parser.add_argument('--nine',type=int,choices=range(5),default=4,
                        help='number of final passes at width nine')
    args=parser.parse_args()
    keys=args.widths
    check(all(k in '3456789' and len(k)==1 for k in keys),'invalid width')
    check(len(set(keys))==len(keys),'repeated width')
    first,second=read(args.first),read(args.cycle23)
    exe=args.multi.resolve()
    root=args.destination
    # A change in the algorithm or binary selects a fresh directory.
    paths=sorted(HERE.glob('*.py'))+[HERE.parent/'verify.py',exe]
    token=sha256(b''.join(p.read_bytes() for p in paths)).hexdigest()
    home=root/token
    books=expand(first)
    for key in keys or list(map(str,range(3,10))):
        books[key]=compile_one(first,second,exe,home,key,args.through,args.nine)
    if not keys:
        save(books,first,root/'best.json.gz')


if __name__=='__main__':
    main()
