"""Validate an explicit two-block grammar and its mark positions."""
from pathlib import Path
from hashlib import sha256
import gzip
import json

from raw import (check, physical, factor, SEED, physical_books, frame_tables,
                 UNIT, list_books, required)
from geometry import Grammar, certify, SLOTS

HERE=Path(__file__).resolve().parent


def inputs():
    where=HERE/'ingredients.json.gz'
    body=where.read_bytes()
    if body[:2]==b'\x1f\x8b':
        body=gzip.decompress(body)
    print('input SHA-256',sha256(body).hexdigest(),flush=True)
    return json.loads(body)


def parse(grammar,sides):
    """Check every sum and product. Infer the mark record before using it."""
    g=Grammar(sides)
    marks=[]
    for idx,step in enumerate(grammar):
        op,*args=step
        if op in ('x','+'):
            check(args and all(type(x) is int and 0<=x<idx for x in args),'not topological')
            if op=='x':
                x,y=args
                check(marks[y] is None,'mark away from slot start')
                tag=marks[x]
                i=g.pair(x,y)
            else:
                check(all(marks[x] is None for x in args),'mark below ambiguous sum')
                i=g.join(args)
                tag=None
        else:
            k,=args
            tag=None
            check(type(k) is int,'bad terminal')
            if op=='seed':
                check(0<=k<len(SEED),'base index')
                i=g._record(('seed',k),1,{1:0,2:1,3:1}.get(k),{1:len(SEED[k])})
            elif op in ('P','Q'):
                i=g._record((op,k),k,None,sides[k][int(op=='Q')])
            elif op=='*':
                i=g.free(k)
            else:
                check(op in ('markP','markQ') and 1<=k<=9,'unrecognized atom')
                i=g._record((op,k),k,None,UNIT)
                tag=(k,int(op=='markQ'))
        check(i==idx,'repeated state')
        marks.append(tag)
    return g,marks


def block_data(g,markers,blocks,scheme):
    check(len(blocks)==5,'block count')
    groups=[]
    for rows in blocks:
        check(rows,'empty block')
        group=[]
        for plain,chosen,js in rows:
            check(len(plain)==len(chosen)==3,'triple')
            check(all(type(x) is int and 0<=x<len(markers) for x in plain+chosen),
                  'triple indices')
            check(all(markers[x] is None for x in plain),'anchor right must be plain')
            check(all(type(j) is int for j in js) and len(js)<=2 and
                  sorted(js)==[j for j,x in enumerate(chosen) if markers[x] is not None],
                  'slot list')
            state=[]
            for j,(x,y) in enumerate(zip(plain,chosen,strict=True)):
                if j not in js:check(x==y,'unexpected substitution')
                state.append((x,(y,*markers[y]) if j in js else None))
            group.append((state,js))
        groups.append(group)
    check(len(scheme['rows'])==5 and all(len(r)==2 and all(
          type(x) is int and 0<=x<len(blocks) for x in r) for r in scheme['rows']),
          'outer product')
    return certify(g,{**scheme,'blocks':[[j] for j in range(5)]},groups)


def prepare(doc,details=False):
    fs=list(map(factor,doc['factors']))
    check(len(fs)==217 and tuple(fs[:7])==SEED,'physical dictionary')
    for f in fs:physical(f)
    books={int(k):list(map(tuple,v)) for k,v in doc['side'].items()}
    check(set(books)==set(range(3,10)) and all(type(i) is int and 0<=i<=len(fs)
          for rows in books.values() for r in rows for i in r),'book indices')
    sides=physical_books(fs,books)
    g,marks=parse(doc['grammar'],sides)
    local,plain=block_data(g,marks,doc['blocks'],doc['scheme'])
    frames=frame_tables(fs,doc['auxiliary'])
    if details:return local,plain,frames,g,marks,sides
    return (local,plain,frames)


def lists(doc,frames,updated):
    words={int(k):r[:] for k,r in doc['auxiliary']['rowsets'].items()}
    check(list(map(len,[words[2],words[3],words[4]]))==[7,12,29],'outer word counts')
    if updated:
        check(words[4].count('NVAB')==1,'expected original term')
        words[4][words[4].index('NVAB')]='ZVAB'
    return list_books(frames,words,required(doc['scheme']))
