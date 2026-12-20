"""Regenerate the CRT tables, replay recorded intervals and optionally rerun each lift."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
import json
import os
import platform
import sys

from fields import table as generate
from audit.verify import audit_logs, table as independent

BASE = Path(__file__).resolve().parent
REFERENCE = BASE/'records'
TOTAL = {16: 623376675, 13: 38084907, 38: 38084907}


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def certify(path,u):
    # Independent table derivation and a byte-exact check of digit order.
    rows = independent(path,u)
    expected = generate(u)
    assert [list(x) for x in rows] == expected
    data = ''.join(f'{a>>64:x} {a%(1<<64):x} {b>>64:x} {b%(1<<64):x}\n'
                   for row in expected for a,b in row)
    assert path.read_bytes()==data.encode('ascii')
    return digest(path)


def summary(path,u,method):
    lines = path.read_text().splitlines()
    total = TOTAL[u]
    begin = total//2
    if method=='columns':
        assert len(lines)==3
    else:
        stride = 31**4 if u==16 else 4*509**2
        cursor, count = begin, 0
        for line in lines[:-3]:
            tag, a, b, lifted, hits = line.split()
            assert tag=='part' and int(a)==cursor
            cursor=min(cursor+stride,total)
            assert int(b)==cursor and int(a)<cursor and int(lifted)>=count
            count=int(lifted)
            assert int(hits)==0
        assert cursor==total
    tail=lines[-3:]
    hists=[]
    for flag,line in zip(('consistent','inconsistent'),tail[1:]):
        label,*bins=line.split()
        assert label==flag and len(bins)==43
        hists.append(list(map(int,bins)))
        assert min(hists[-1])>=0
    assert sum(map(sum,hists))==total-begin
    # Python integers preclude aggregate counter wraparound in this check.
    lifts=sum(val << i for i,val in enumerate(hists[0]))
    assert lifts<2**64
    assert tail[0]==f'total {begin} {total} {total-begin} {lifts} 0'
    if method=='rows':
        assert lifts==count
    return dict(representatives=total-begin,inconsistent=sum(hists[1]),
                consistent=sum(hists[0]),lifts=lifts,survivors=0)


def reconcile(path,u):
    rows = path/f'axis{u}.log'
    cols = path/f'col{u}.out'
    s = summary(rows,u,'rows')
    assert s==summary(cols,u,'columns')
    assert lines3(rows)==cols.read_bytes()
    audit_logs(path,u,TOTAL[u])
    return s


def lines3(path):
    return b''.join(path.read_bytes().splitlines(keepends=True)[-3:])


def compile_binaries(folder, methods, portable):
    cxx = os.environ.get('CXX','c++')
    opts = ['-std=c++17','-O3','-Wall','-Wextra']
    if not portable:
        opts.append('-march=native')
    sources = [('rows.cpp','rows16',[]), ('rows.cpp','rowsPair',['-DPAIRED']),
               ('columns.cpp','columns',[]),('pivots.cpp','pivots',[])]
    provenance = {}
    for cpp,exe,flags in sources:
        if ('columns' if exe=='pivots' else cpp[:-4]) not in methods:
            continue
        command = [cxx,*opts,*flags,cpp,'-o',exe]
        src = BASE/cpp
        run([*command[:-3],src,'-o',folder/exe],check=True)
        provenance[exe] = dict(build=command,source=digest(src),binary=digest(folder/exe))
    return provenance


def calculate(folder, methods, portable):
    folder.mkdir(exist_ok=True,parents=True)
    if any(folder.iterdir()):
        raise ValueError('The build directory must be empty')
    for u in TOTAL:
        tab = folder/f'table{u}'
        tab.write_bytes((REFERENCE/tab.name).read_bytes())
        certify(tab,u)
    prov = compile_binaries(folder,methods,portable)
    report = dict(machine=platform.machine(),compiler=run(
        [os.environ.get('CXX','c++'),'--version'],capture_output=True,
        text=True,check=True).stdout.splitlines()[0],programs=prov,runs=[])
    for u,total in TOTAL.items():
        tab = folder/f'table{u}'
        for method in methods:
            exe = ('rows16' if u==16 else 'rowsPair') if method=='rows' else 'columns'
            out = folder/(f'axis{u}.log' if method=='rows' else f'col{u}.out')
            cmd = ['./'+exe,tab.name]
            if method=='columns':
                if u == 16:
                    exe='pivots'
                    cmd[0]='./'+exe
                cmd.append(str(u))
            cmd.extend([str(total//2),str(total)])
            print(' '.join(cmd),flush=True)
            checksum = certify(tab,u)
            with out.open('xb') as stream:
                result = run(cmd,cwd=folder,stdout=stream,check=True)
            assert digest(tab)==checksum and digest(folder/exe)==prov[exe]['binary']
            info=summary(out,u,method)
            print(info,flush=True)
            report['runs'].append(dict(axis=u,command=cmd,exit=result.returncode,
                table=checksum,output=out.name,sha256=digest(out),**info))
            (folder/'run.json').write_text(json.dumps(report,indent=2)+'\n')
            if (REFERENCE/out.name).is_file():
                assert out.read_bytes()==(REFERENCE/out.name).read_bytes()
    if set(methods)=={'columns','rows'}:
        for u in TOTAL:
            reconcile(folder,u)


def main():
    if not __debug__:
        raise ValueError('Enable assertions')
    a=ArgumentParser(description=__doc__)
    a.add_argument('--rerun',type=Path,metavar='EMPTY_BUILD_DIR')
    a.add_argument('--method',choices=('rows','columns','both'),default='both')
    a.add_argument('--portable',action='store_true',help='omit -march=native')
    a.add_argument('--tables-only',action='store_true',help='only verify three input tables')
    args=a.parse_args()
    for u in TOTAL:
        print('table',u,certify(REFERENCE/f'table{u}',u),flush=True)
    if args.tables_only:
        return
    if args.rerun:
        methods=['rows','columns'] if args.method=='both' else [args.method]
        calculate(args.rerun.resolve(),methods,args.portable)
    report=json.loads((REFERENCE/'run.json').read_text())
    programs = report['programs']
    for exe in ('rows16','rowsPair','columns','pivots'):
        src='rows.cpp' if exe.startswith('rows') else exe+'.cpp'
        assert programs[exe]['source']==digest(BASE/src)
        assert programs[exe]['build'][-3:]==[src,'-o',exe]
        assert len(bytes.fromhex(programs[exe]['binary']))==32
    expected={(u,m) for u in TOTAL for m in ('rows','columns')}
    for rec in report['runs']:
        u=rec['axis']
        method='rows' if rec['output']==f'axis{u}.log' else 'columns'
        expected.remove((u,method))
        if method=='rows':
            exe='rows16' if u==16 else 'rowsPair'
            cmd=['./'+exe,f'table{u}']
        else:
            exe='pivots' if u==16 else 'columns'
            assert rec['output']==f'col{u}.out'
            cmd=['./'+exe,f'table{u}',str(u)]
        assert rec['command']==cmd+[str(TOTAL[u]//2),str(TOTAL[u])]
        assert rec['table']==digest(REFERENCE/f'table{u}') and rec['exit']==0
        assert rec['sha256']==digest(REFERENCE/rec['output'])
        counts=summary(REFERENCE/rec['output'],u,method)
        assert all(rec[k]==v for k,v in counts.items())
    assert not expected
    for u in TOTAL:
        print('confirmed',u,reconcile(REFERENCE,u))


if __name__=='__main__':
    main()
