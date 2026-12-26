"""Replay sign assignments for the order-twelve action exchanging the masks."""
from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from math import gcd,lcm
from pathlib import Path
import json
import subprocess

import check_pair

if not __debug__:
    raise SystemExit("Enable assertions.")

Q=262145
CODE=Path(__file__).resolve().parent
E=CODE.parent/'evidence'
PROGRAMS=('axis_exchange','check_axis_exchange')
BOOK='c842022225cad059e6065818646e4cb818538236b1b40426fb7e28c140e88ef2'
RAW='800d7b0c41a8519ceb087c60c0dee977cf0c593d4a72238bec21018ba24209ef'


def digest(d):
    return sha256(d).hexdigest()


@cache
def sizes():
    # The full-period second coordinates are free under the stabilizer
    # of the first coordinate. Count them before taking this quotient.
    periods={}
    reps=[]
    for i in range(Q):
        if i in periods:continue
        orbit=[i]
        while 2*orbit[-1]%Q!=i:orbit.append(2*orbit[-1]%Q)
        assert i==min(orbit) and 36%len(orbit)==0
        periods.update(dict.fromkeys(orbit,len(orbit)))
        reps.append(i)
    counts={}
    for d in set(periods.values()):
        assert sum(e==d for e in periods.values())>0
        assert sum(d%e==0 for e in periods.values())==gcd(Q,2**d-1)
        n=sum(lcm(e,d)==36 for e in periods.values())
        assert n*d%36==0
        counts[d]=n*d//36
    v=[counts[periods[i]]for i in reps]
    assert len(v)==7287 and sum(v)==1908888800
    return v


def validate(i,v):
    assert len(v)==21 and all(type(x)is int and x>=0 for x in v)
    assert sum(v[1:11])==v[0]==sizes()[i]
    assert v[0]-v[1]>=v[11]>=v[12] and v[13]<28 and v[14]>=v[15]>=v[16]
    assert v[12]<=v[14]<=v[12]*(1<<v[13])
    assert v[16]<=v[17]<=v[16]*166
    assert v[18]<1<<64 and v[19]<1<<64 and v[20]==0


def output(i,v):
    return 'record '+' '.join(map(str,[i,i+1,*v]))


def historical(entries,source,record):
    header,order,checksum,changes=record
    lines=source.read_bytes().splitlines(keepends=True)
    # Recover the exact sources of the recorded runs before warning cleanup.
    for k,old,new in changes:
        assert lines[k]==new.encode()
        lines[k]=old.encode()
    assert header[0]==digest(b''.join(lines)) and len(bytes.fromhex(header[1]))==32
    assert sorted(order)==list(range(len(entries)))
    rows=[json.dumps(header)]
    for i in order:
        line=output(i,entries[i])
        rows.append(json.dumps([digest(line.encode()),line],separators=(',',':')))
    stream=('\n'.join(rows)+'\n').encode()
    assert digest(stream)==checksum
    return stream


@cache
def read():
    data=(E/'exchange-lifts.json').read_bytes()
    meta=(E/'exchange-runs.json').read_bytes()
    assert digest(data)==BOOK and digest(meta)==RAW
    table=json.loads(data)
    assert len(table)==len(sizes())
    entries=[]
    for i,(lo,hi,*v)in enumerate(table):
        assert lo==i and hi==i+1
        validate(i,v)
        entries.append(v)
    logs=json.loads(meta)
    assert set(logs)==set(PROGRAMS)
    for name in PROGRAMS:historical(entries,CODE/(name+'.cpp'),logs[name])
    return entries


def totals(entries):
    return [max(row)if k==13 else sum(row)for k,row in enumerate(zip(*entries))]


def verify():
    v=totals(read())
    assert v[:18]==[1908888800,1314035242,438318274,153433356,3057723,44149,56,0,0,0,0,425320469,23136617,12,584839644,26676255,3263031,4343047]
    print('Interchanged masks',v[0],'weight test',v[11],'consistent',v[12],
          'max dimension',v[13],'assignments',v[14],'balanced',v[15],'lag 111',v[16])


def trial(exe,folder,ids,control=False):
    stamp=digest(exe.read_bytes())
    journal=folder/('exchange-'+stamp+('-test'if control else '')+'.jsonl')
    done={}
    def accept(i,line):
        assert 0<=i<len(sizes()) and i not in done
        assert line==output(i,read()[i])
        done[i]=line
    if journal.exists():
        for raw in journal.read_bytes().splitlines(keepends=True):
            assert raw.endswith(b'\n')
            h,line=json.loads(raw)
            assert h==digest(line.encode())
            accept(int(line.split()[1]),line)
    missing=[i for i in ids if i not in done]
    if not missing:return
    args=[exe,'control']if control else [exe]
    with journal.open('a')as out,(folder/'exchange-times.log').open('a')as log,subprocess.Popen(
            args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=log,text=True)as p:
        assert p.stdout.readline().split()==['catalogue',str(Q),str(len(sizes()))]
        for i in missing:
            p.stdin.write(f'{i} {i+1}\n')
            p.stdin.flush()
            s=p.stdout.readline().strip()
            if s=='solution':
                words=[p.stdout.readline().strip()for _ in range(2)]
                assert all(len(u)==333 and set(u)=={'+','-'}for u in words)
                pair=[[1 if a=='+'else -1 for a in u]for u in words]
                path=folder/f'exchange-pair-{i}.json'
                path.write_text(json.dumps(pair)+'\n')
                assert check_pair.check(pair)['accepted']
                raise SystemExit(f'Verified pair in {path}')
            accept(i,s)
            out.write(json.dumps([digest(s.encode()),s],separators=(',',':'))+'\n')
            out.flush()
            if len(done)%128==0:print(exe.name,len(done),flush=True)
        p.stdin.close()
        assert not p.stdout.read() and p.wait()==0
    assert all(i in done for i in ids)


def replay(state,small=False):
    verify()
    ids=[0,1,37,7211]if small else range(len(sizes()))
    for name in PROGRAMS:
        trial(state.compile(name),state.folder,ids,small)
    print('Agreed on',len(ids),'intervals')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path)
    parser.add_argument('--sample',action='store_true')
    args=parser.parse_args()
    if args.cache is None:
        assert not args.sample
        verify()
    else:
        from replay import Replay
        replay(Replay(args.cache),args.sample)
