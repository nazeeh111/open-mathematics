#!/usr/bin/env python3
"""Regenerate, kernel-check and audit the concrete seven-cycle proof."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
WORK=HERE.parent/'.work'/'lean'
UPPER=('Lovasz.all_powers','Lovasz.upper_bracket','Lovasz.ceiling')
REQUIRED=('seven_cycle_code','strict_comparison','strict_chain','exact_bracket',
          'capacity_lower','lower_iff','alpha_700','capacity_cut',*UPPER)
STANDARD={'propext','Classical.choice','Quot.sound'}
BANNED=re.compile(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|extern|run_tac)\b')
IMPORT=re.compile(r'^import\s+([\w.]+)\s*$',re.MULTILINE)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def quoted_axioms(reply,names):
    seen={}
    for n in names:
        pat=(rf"'C7\.{re.escape(n)}' (?:does not depend on any axioms|"
             r"depends on axioms: \[([^\]]*)\])")
        match=re.search(pat,reply)
        if not match:
            raise RuntimeError(f'No axiom audit for C7.{n}')
        deps=set(filter(None,(match[1] or '').split(', ')))
        if deps-STANDARD:
            raise RuntimeError(f'Extra axioms for C7.{n}: {deps-STANDARD}')
        seen[n]=sorted(deps)
    return seen


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,help='dedicated build directory')
    parser.add_argument('--books',type=int,nargs='+',choices=range(2,10),
                        help='check only these numerical side codes and their dependencies')
    parser.add_argument('--side-data',type=Path,
                        help='use another side code file for --books only')
    parser.add_argument('--through',help='stop after this dependency for a partial build')
    parser.add_argument('--compact',action='store_true',
                        help='check the separately pinned, smaller intermediate certificate')
    parser.add_argument('--placement',action='store_true',
                        help='check the 32-version intermediate placement')
    parser.add_argument('--assembly-only',action='store_true',
                        help='check the conditional assembly through Mass')
    parser.add_argument('--report',type=Path,
                        help='alternative numerical profile for --assembly-only')
    parser.add_argument('--upper-only',action='store_true',
                        help='check the all-powers upper bound without numerical code data')
    parser.add_argument('--replay',action='store_true',
                        help='also replay every proof module with leanchecker')
    parser.add_argument('--jobs',type=int,choices=range(1,9),default=1,
                        help='number of independent Lean processes (default 1)')
    args=parser.parse_args()
    if args.side_data and not args.books:
        parser.error('--side-data needs --books')
    if args.books and (args.through or args.upper_only):
        parser.error('--books is a separate partial build')
    if args.compact and (args.upper_only or args.side_data):
        parser.error('--compact cannot be combined with --upper-only or --side-data')
    if args.report and not args.assembly_only:
        parser.error('--report needs --assembly-only')
    if args.assembly_only and (args.upper_only or args.books or args.through):
        parser.error('--assembly-only is a separate partial build')
    if args.placement and (args.compact or args.books or args.upper_only or args.report):
        parser.error('--placement is a separate target')
    target='Checkpoint' if args.compact else ('Placement' if args.placement else 'Acceptance')
    top=None if args.books or args.assembly_only else ('Upper' if args.upper_only else target)
    required=UPPER if args.upper_only else REQUIRED
    if top in ('Acceptance','Placement'):
        required=(*required,'last_comparison','improved')
    if top=='Acceptance':
        required=(*required,'wider_books','price_step',
                  'public_comparisons','reported_comparison','short_comparisons',
                  'fine_bracket','fine_lower','gap_units',
                  'short_interval','root_interval','short_code','beats_placement','short_cut',
                  'template_family','capacity_from_templates','recursive_lower','explicit_comparison','template_gap',
                  'Refined.root_interval','Refined.improved_cut','Refined.gap',
                  'refined_family','refined_cut','refined_lower','refined_finite',
                  'Forest.root_interval','Forest.improved_cut','Forest.gap',
                  'forest_family','forest_cut','forest_lower','forest_finite')
    where=WORK.with_name('lean-compact') if args.compact else WORK
    if args.placement:
        where=WORK.with_name('lean-placement')
    out=(args.out or where).resolve()
    if out==HERE or out in HERE.parents:
        raise ValueError('Use a separate build directory')
    out.mkdir(exist_ok=True,parents=True)
    prefix=Path(subprocess.check_output(['lean','--print-prefix'],cwd=HERE,text=True).strip())
    lean=prefix/'bin/lean'
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    expected=(HERE/'lean-toolchain').read_text().strip().split(':v')[-1]
    if 'version '+expected+',' not in version:
        raise ValueError('Expected Lean '+expected+' but found '+version)
    print(version,flush=True)
    env=dict(os.environ,LEAN_PATH=str(out),LEAN_NUM_THREADS='2')
    for path in sorted(HERE.glob('*.lean')):
        data=path.read_bytes()
        target=out/path.name
        if not target.exists() or target.read_bytes()!=data:
            target.write_bytes(data)
    if not args.upper_only:
        selected=list(map(str,sorted(set(args.books or ()))))
        data=HERE.parent/'data'
        side=data/'checkpoint.json.gz' if args.compact else args.side_data
        report=data/('checkpoint.json' if args.compact else 'verified.json')
        if args.placement:
            report=data/'placement.json.gz'
        alt=['--data',str(side.resolve())] if side else []
        if args.placement:
            alt.append('--placement')
        if args.assembly_only:
            alt=['--seed-only']
            if args.report:
                report=args.report.resolve()
        subprocess.run([sys.executable,'-B',str(HERE/'generate.py'),str(out),*selected,*alt],
                       cwd=HERE,check=True)
        if not args.books:
            subprocess.run([sys.executable,'-B',str(HERE/'compose.py'),str(out),str(report)],
                           cwd=HERE,check=True)
    record=out/'checked.json'
    marks=json.loads(record.read_text()) if record.exists() else {}
    ordered={}
    dependencies={}
    def scan(name):
        if name=='Std' or name in ordered:
            return
        if not re.fullmatch('[A-Za-z0-9_]+',name):
            raise ValueError('Unexpected dependency '+name)
        path=out/(name+'.lean')
        text=path.read_text()
        if BANNED.search(text):
            raise ValueError('Unsupported proof command in '+path.name)
        imports=IMPORT.findall(text)
        for mod in imports:
            scan(mod)
        dependencies[name]={i for i in imports if i!='Std'}
        material=[version,text,*[ordered[i] for i in imports if i!='Std']]
        ordered[name]=digest(json.dumps(material).encode())
    if args.assembly_only:
        scan('Tally' if report.suffix=='.json' and len(json.loads(report.read_text()).get('copy_summary',[]))==39 else 'Mass')
    elif args.books:
        import gzip
        witness=side or data/'code.json.gz'
        raw=witness.read_bytes()
        obj=json.loads(gzip.decompress(raw) if raw[:2]==b'\x1f\x8b' else raw)
        keys=['2',*obj['books']]
        for k in selected:
            if k not in keys:
                raise ValueError('No primary book '+k)
            for key in keys:
                if key.split(',')[0]==k:
                    scan('Book'+key.replace(',',''))
            for left,right in obj.get('links',[]):
                if left==k:
                    scan('Direction'+left)
    else:
        scan(top)
    if args.through and args.through not in ordered:
        raise ValueError('Unknown proof module '+args.through)

    def store():
        temp=record.with_suffix('.pending')
        temp.write_text(json.dumps(marks,indent=2)+'\n')
        temp.replace(record)

    def run(argv,log):
        with log.open('w') as f:
            result=subprocess.run(argv,stdout=f,stderr=subprocess.STDOUT,cwd=out,env=env)
        reply=log.read_text()
        if result.returncode or re.search(r'(?:^|\s)(?:warning|error):',reply,re.M):
            print(reply[-4000:],file=sys.stderr)
            raise RuntimeError('Failed, see '+str(log))
        return reply

    checked=list(ordered)
    if args.through:
        checked=checked[:checked.index(args.through)+1]
    indices={m:j for j,m in enumerate(checked,1)}

    def cached(mod):
        obj=out/(mod+'.olean')
        entry=marks.get(mod,{})
        return (mod!=top and entry.get('src')==ordered[mod] and obj.is_file()
                and digest(obj.read_bytes())==entry.get('obj'))

    def compile_module(mod):
        obj=out/(mod+'.olean')
        print(f'Compile {indices[mod]}/{len(ordered)} {mod}',flush=True)
        code=run([lean,'-DwarningAsError=true','-j2','-o',obj.name,mod+'.lean'],
                 out/(mod+'.build.log'))
        item={'src':ordered[mod],'obj':digest(obj.read_bytes())}
        if mod==top:
            print(code.strip(),flush=True)
            item['axioms']=quoted_axioms(code,required)
        return item

    def replay_module(mod):
        print(f'Replay {indices[mod]}/{len(checked)} {mod}',flush=True)
        code=run([prefix/'bin/leanchecker','-v',mod],out/(mod+'.replay.log'))
        if 'replaying '+mod not in code:
            raise RuntimeError('Missing kernel replay for '+mod)

    # A module becomes available only after its imports are complete. The
    # main thread updates the checkpoint, including after individual replays.
    pending=set(checked)
    ready=set()
    replays=set()
    running={}
    def built(mod):
        ready.add(mod)
        if args.replay and not marks[mod].get('replay'):
            replays.add(mod)

    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        while pending or replays or running:
            while len(running)<args.jobs:
                mod=next((m for m in checked if m in pending and dependencies[m]<=ready),None)
                if mod is not None:
                    pending.remove(mod)
                    if cached(mod):
                        built(mod)
                    else:
                        running[executor.submit(compile_module,mod)]=(mod,False)
                elif replays:
                    mod=min(replays,key=indices.get)
                    replays.remove(mod)
                    running[executor.submit(replay_module,mod)]=(mod,True)
                else:
                    break
            if not running:
                if pending:
                    raise RuntimeError('Unresolved dependencies: '+str(sorted(pending)))
                break
            complete,_=wait(running,return_when=FIRST_COMPLETED)
            for future in complete:
                mod,replay=running.pop(future)
                result=future.result()
                if replay:
                    marks[mod]['replay']=True
                else:
                    marks[mod]=result
                    built(mod)
                store()
    if args.assembly_only:
        print('Checked assembly conditional on the side-code hypotheses. Partial build only.')
        return
    if args.books:
        print('Checked selected side codes '+', '.join(selected)+'. Partial build only.')
        return
    if checked[-1]!=top:
        print('Partial build through '+checked[-1]+'. Run again without --through for the theorem.')
        return
    report={'toolchain':version,'target':top,'modules':len(checked),
            'kernel_replays':sum(marks[m].get('replay',False) for m in checked),
            'source_root':ordered[top],
            'target_sha256':digest((out/(top+'.lean')).read_bytes()),
            'axioms':marks[top]['axioms']}
    (out/'proof-report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(f"PASS. {len(ordered)} checked modules, {len(required)} axiom checks.")
    if args.replay:
        print('All project modules replayed by leanchecker.')


if __name__=='__main__':
    main()
