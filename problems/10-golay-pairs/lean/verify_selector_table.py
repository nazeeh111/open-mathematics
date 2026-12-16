"""Generate, compile, and check batches of actual binary sign exclusions.

The complete argument from the original length to the finite table is
mathematical and computational. This driver only proves the sign stage.
"""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import replay_odd_signs as replay
from golay_support import product, star

HERE=Path(__file__).resolve().parent
AXIOMS='[propext, Classical.choice, Quot.sound]'
DEPS=['Golay','Mirror','SelectorIdentity','FromGolay','SignParity','QuadraticSigns',
      'MajoritySigns','Walsh136','GenericPacked','HalfReflection164Packed',
      'GenericWalsh','ExactCharacterTree','BinaryWitness','OddSignArchive','CheckedSelectorTable']


def digest(data):
    return sha256(data).hexdigest()


def load_rows(raw,n):
    seen=set()
    assert raw and raw.endswith(b'\n')
    full=(1<<n)-1
    for line in raw.decode('ascii').splitlines():
        tag,ss,tt,status=line.split('\t')
        assert tag.isdecimal() and status in ('parity','mod8','exact')
        s,t=int(ss,16),int(tt,16)
        assert ss==hex(s) and tt==hex(t) and (s,t) not in seen
        assert 0<s<=full and 0<t<=full and s&t&1
        assert s^star(s,n)==t^star(t,n)==full
        assert product(s,t)^product(full,s&t)==((n//2%2)<<(n-1))
        seen.add((s,t))
        yield line+'\n',s,t,status


def source(n,records):
    table=''.join(line for line,*_ in records).encode()
    name=f'Signs{n}_{digest(table)[:24]}'
    code=['import CheckedSelectorTable','import HalfReflection164Packed',
          'import ExactCharacterTree','import BinaryWitness','',
          'set_option Elab.async false','set_option maxHeartbeats 0',
          'set_option maxRecDepth 100000','']
    entries=[];methods=Counter()
    for _,s,t,status in records:
        kind,case,block=replay.generate(n,s,t)
        if kind=='witness':
            raise ArithmeticError(block.decode())
        methods[kind]+=1
        lines=[l for l in block.decode().splitlines()
               if not l.startswith(('import ','#print axioms','set_option '))]
        if n>=150 and kind=='parity':
            lines=[l.replace('GenericPacked.check','HalfReflection164Packed.check')
                   .replace(f'GenericPacked.excludes {n} (by decide)',
                            f'HalfReflection164Packed.excludes {n} (by decide) (by decide)')
                   for l in lines]
        code.extend(lines)
        entries.append(f'  ⟨{s:#x},{t:#x},{case}.both.1⟩')
    code.extend(['',f'namespace {name}',f'def input : String := include_str "{name}.tsv"',
                 f'def checked : List (OddSignArchive.Checked {n}) := [',
                 ',\n'.join(entries),']',
                 'private theorem exact_parse : OddSignArchive.parse input =',
                 '    some (checked.map OddSignArchive.pair) := by decide +kernel',
                 f'def part : CheckedSelectorTable.Part {n} := ⟨input,checked,exact_parse⟩',
                 f'theorem result : CheckedSelectorTable.rejects {n} input :=',
                 '  CheckedSelectorTable.all_parts [part] _ (List.mem_cons_self ..)',
                 '#print axioms result',f'end {name}',''])
    return name,table,'\n'.join(code).encode(),dict(methods)


def build(name,code,work,lean,env,context,extra=b''):
    src=work/(name+'.lean')
    log=work/(name+'.log')
    obj=work/(name+'.olean')
    pin=work/(name+'.json')
    expected=f"'{name}.result' depends on axioms: {AXIOMS}"
    tag=digest(code+extra+context)
    if (pin.is_file() and src.is_file() and obj.is_file() and log.is_file()
            and src.read_bytes()==code and log.read_text().strip()==expected):
        record=json.loads(pin.read_text())
        if record.get('id')==tag and record.get('object')==digest(obj.read_bytes()):
            return record
    src.write_bytes(code)
    if b'sorry' in code or b'native_decide' in code or re.search(rb'\baxiom\b',code):
        raise ValueError('unexpected command in generated source')
    with log.open('w') as f:
        result=subprocess.run(lean+[f'--root={work}','-j1','-s','65536','-DwarningAsError=true',
                               '-o',str(obj),str(src)],env=env,cwd=HERE,
                              stdout=f,stderr=subprocess.STDOUT)
    if result.returncode or log.read_text().strip()!=expected:
        raise ValueError(f"failed proof or axiom check in {log}: {log.read_text()[:1200]}")
    record=dict(name=name,id=tag,code=digest(code),object=digest(obj.read_bytes()),axioms=expected)
    pending=pin.with_suffix('.tmp')
    pending.write_text(json.dumps(record,sort_keys=True)+'\n')
    pending.replace(pin)
    return record


def run(args):
    n=args.length
    raw=args.table.read_bytes()
    records=list(load_rows(raw,n))
    work=args.output.resolve()
    work.mkdir(exist_ok=True,parents=True)
    assert 1<n<=300 and n%2==0 and args.batch>0 and records
    lean=args.lean
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(work),str(HERE)]))
    version=subprocess.check_output(lean+['--version'],cwd=HERE,env=env,text=True).strip()
    if '4.19.0' not in version:
        raise RuntimeError(version)
    graph={m+s:digest((HERE/(m+s)).read_bytes()) for m in DEPS for s in ['.lean','.olean']}
    context=json.dumps([graph,version],sort_keys=True).encode()
    units=[];counts=Counter()
    def prove(start):
        block=records[start:start+args.batch]
        name,data,code,kinds=source(n,block)
        (work/(name+'.tsv')).write_bytes(data)
        rec=build(name,code,work,lean,env,context,data)
        print(name,start,len(block),kinds,flush=True)
        return dict(rec,rows=len(block),table=digest(data)),kinds
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for unit,kinds in pool.map(prove,range(0,len(records),args.batch)):
            units.append(unit)
            counts.update(kinds)
    modules=[r['name'] for r in units]
    assert b''.join((work/(name+'.tsv')).read_bytes() for name in modules)==raw==args.table.read_bytes()
    name=f'SignTable{n}'
    lines=['import CheckedSelectorTable',*['import '+m for m in modules],'',f'namespace {name}',
           f'def parts : List (CheckedSelectorTable.Part {n}) := [',
           ',\n'.join('  '+m+'.part' for m in modules),']',
           'def archive : List String := parts.map CheckedSelectorTable.Part.text',
           'theorem result (text : String) (h : text ∈ archive) :',
           f'    CheckedSelectorTable.rejects {n} text :=',
           '  CheckedSelectorTable.all_parts parts text h',
           '#print axioms result',f'end {name}','']
    aggregate=build(name,'\n'.join(lines).encode(),work,lean,env,context,
                    json.dumps(units,sort_keys=True).encode())
    receipt=dict(length=n,table=digest(raw),entries=len(records),methods=dict(counts),
                 toolchain=version,dependencies=graph,units=units,aggregate=aggregate,
                 generator=digest(Path(__file__).read_bytes()))
    (work/'verified.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    if args.compare:
        archived=json.loads(args.compare.read_bytes())
        # Object hashes and host-dependent cache keys vary across builds.
        # Compare the compiled source, table, axiom checks and dependency sources.
        def portable(rec):
            common={k:rec[k] for k in ('length','table','entries','methods','generator')}
            common['sources']={k:v for k,v in rec['dependencies'].items() if k.endswith('.lean')}
            common['proofs']=[{k:v for k,v in u.items() if k not in ('id','object')}
                              for u in rec['units']+[rec['aggregate']]]
            return common
        assert portable(receipt)==portable(archived)
    print(aggregate['axioms'],len(records),dict(counts),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('length',type=int)
    ap.add_argument('table',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--batch',type=int,default=32)
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--compare',type=Path)
    ap.add_argument('--lean',nargs='+',default=['lean'])
    run(ap.parse_args())
