"""Resumable exact replay. Each completed part is checked against its transcript.

With no selectors, check just the certificates. Use --help to see
all exhaustive calculations, or select --all to run every group.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE.")

CODE=Path(__file__).resolve().parent
ROOT=CODE.parent
EVIDENCE=ROOT/'evidence'
POWERS=(16,64,76,112,172,256,268,304)


def require(v,label):
    if not v:
        raise RuntimeError(label)


def digest(path):
    h=sha256()
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):
            h.update(b)
    return h.hexdigest()


def compare(data,expected,label):
    if data!=expected:
        a,b=data.splitlines(),expected.splitlines()
        j=next((i for i in range(min(len(a),len(b))) if a[i]!=b[i]),min(len(a),len(b)))
        raise RuntimeError(f'{label}: mismatch at line {j+1}, lengths {len(a)} and {len(b)}')


class Replay:
    def __init__(self,folder):
        self.folder=Path(folder)
        self.folder.mkdir(parents=True,exist_ok=True)
        self.built={}
        self.cxx=os.environ.get('CXX','c++')

    def compile(self,program):
        if program in self.built:
            return self.built[program]
        cpp=CODE/(program+'.cpp')
        args=[self.cxx,'-std=c++17','-O3','-Wall','-Wextra','-Wpedantic']
        version=subprocess.check_output([self.cxx,'--version'])
        inputs=cpp.read_bytes()
        for name in ('trits.hpp','sextic.hpp','ortho.hpp','audit_arith.hpp','audit_six.hpp','rank_even.hpp','even_ball.hpp',
                     'graph_phase.hpp','check_graph_phase.hpp'):
            if ('"'+name+'"').encode() in inputs:
                inputs+=(CODE/name).read_bytes()
        key=sha256(inputs+str(args).encode()+version).hexdigest()[:20]
        path=self.folder/(program+'-'+key)
        mark=path.with_suffix('.sha256')
        if not path.is_file() or not mark.is_file() or digest(path)!=mark.read_text():
            temp=path.with_suffix('.building')
            subprocess.run([*args,str(cpp),'-o',str(temp)],check=True)
            temp.replace(path)
            mark.write_text(digest(path))
        self.built[program]=path
        return path

    def job(self,name,command,*,sources=(),stdin=None,out=None,err=b''):
        # Invalidate an old result if any executable, argument, source or
        # input has changed. Never count a temporary file as a completed run.
        command=list(map(str,command))
        paths=list(sources)
        if stdin is not None:
            paths.append(stdin)
        key=[command,[(str(p),digest(Path(p))) for p in paths],digest(Path(command[0]))]
        stamp=sha256(json.dumps(key).encode()).hexdigest()
        base=self.folder/name
        base.mkdir(exist_ok=True)
        stdout,stderr,stampfile=[base/t for t in ('out','err','complete')]
        def current():
            return [stamp,digest(stdout),digest(stderr)]
        old=(stampfile.is_file() and stdout.is_file() and stderr.is_file() and
             json.loads(stampfile.read_text())==current())
        if not old:
            print('running',name,flush=True)
            a,b=base/'out.tmp',base/'err.tmp'
            with a.open('wb') as f,b.open('wb') as g:
                if stdin is None:
                    result=subprocess.run(command,stdout=f,stderr=g,stdin=subprocess.DEVNULL)
                else:
                    with Path(stdin).open('rb') as data:
                        result=subprocess.run(command,stdout=f,stderr=g,stdin=data)
            if result.returncode:
                raise RuntimeError(f'{name}: status {result.returncode}, see {b}')
            if out is not None:
                compare(a.read_bytes(),out,name)
            if err is not None:
                compare(b.read_bytes(),err,name+' stderr')
            a.replace(stdout)
            b.replace(stderr)
            reference=base/'stamp.tmp'
            reference.write_text(json.dumps(current()))
            reference.replace(stampfile)
        else:
            if out is not None:
                compare(stdout.read_bytes(),out,name)
            if err is not None:
                compare(stderr.read_bytes(),err,name+' stderr')
            print('reused',name,flush=True)
        return stdout

    def python(self,name,*args,expected,inputs=()):
        program=CODE/(name+'.py')
        return self.job(name,[sys.executable,'-B',program,*args],sources=[program,*inputs],
                        out=(EVIDENCE/expected).read_bytes())


def proof(cache):
    import audit_v2
    audit_v2.replay(cache)
    import klein
    klein.replay(cache)
    periods=cache.python('periods',expected='period-cases.txt')
    extra=EVIDENCE/'q37-0.pairs'
    tasks=cache.python('tasks',extra,periods,expected='jobs.txt',
                       inputs=[CODE/'periods.py',extra,periods])
    # The trace program recomputes the exceptional 37 list independently.
    cache.job('trace',[cache.compile('trace_check')],stdin=tasks,
              out=(EVIDENCE/'trace.out').read_bytes())
    cache.job('jacobi-data',[cache.compile('jacobi')],out=(EVIDENCE/'jacobi.txt').read_bytes())
    import verify_joins
    expected=verify_joins.inputs(tasks)
    for prog,kind in [('join','job'),('recheck','recheck')]:
        binary=cache.compile(prog)
        ref=(EVIDENCE/(kind+'.txt')).read_bytes().splitlines(keepends=True)
        observed=[]
        for j in range(29):
            lines=[line for line in ref if int(line.split()[1])==j]
            require(lines,f'empty target {j}')
            path=cache.job(f'{prog}-{j}',[binary,j],stdin=tasks,out=b''.join(lines))
            observed.extend(path.read_text().splitlines())
        counts=verify_joins.ledger(observed,expected,kind)
        print(prog,len(observed),counts,'no solutions')
    cos=cache.python('cosines',expected='cosines.txt')
    import four
    cases=json.loads((EVIDENCE/'four.json').read_text())['screen']
    lines=''.join(' '.join(map(str,[*four.entries(k),n]))+'\n' for k,(n,_) in sorted(cases.items()))
    cache.job('quartic-screen',[cache.compile('four')],stdin=cos,
              out=(lines+'counts 5146020 571780 7702 3\n').encode())
    cache.job('quartic-partitions',[sys.executable,'-B',CODE/'four.py','--enumerate'],
              sources=[CODE/'four.py',CODE/'separation.py',CODE/'cosines.py'],
              out=('rounded 7705 positive norm 7702\n'+lines).encode())
    rows=cache.job('small-profiles',[cache.compile('symmetric9')],
                   out=(EVIDENCE/'symmetric9.txt').read_bytes())
    for prog in ('symmetric','symmetric_alt'):
        result=(EVIDENCE/(prog.replace('_','-')+'.txt')).read_bytes().splitlines(keepends=True)
        offset=0
        for j,params in enumerate(rows.read_text().splitlines()):
            start=offset
            while result[offset].startswith((b'possible ',b'row ')):
                offset+=1
            offset+=1
            cache.job(f'{prog}-{j}',[cache.compile(prog),*params.split()],stdin=cos,
                      out=b''.join(result[start:offset]))
        require(offset==len(result),'unexpected Fourier output')


def catalog(cache):
    import centers
    centers.replay(cache)
    cache.job('normalized9',[cache.compile('normalized9')],
              out=(EVIDENCE/'normalized9.txt').read_bytes())
    nine=(EVIDENCE/'nine.txt').read_bytes().splitlines(keepends=True)
    starts=[j for j,v in enumerate(nine) if v.startswith(b'power ')]+[len(nine)]
    require(len(starts)==9,'length-nine transcript')
    for j,p in enumerate(POWERS):
        cache.job(f'nine-{p}',[cache.compile('nine'),p],out=b''.join(nine[starts[j]:starts[j+1]]))
    cache.job('check-nine',[cache.compile('check_nine')],
              out=(EVIDENCE/'independent-nine.txt').read_bytes())
    reference=(EVIDENCE/'catalog37.txt').read_bytes().splitlines(keepends=True)
    checks=(EVIDENCE/'independent37.txt').read_bytes().splitlines(keepends=True)
    all37=[]
    for t in range(13):
        lines=b''.join(x for x in reference if int(x.split()[1])==t)
        path=cache.job(f'length37-{t}',[cache.compile('thirtyseven'),t],err=lines,
                       out=(EVIDENCE/'q37-0.pairs').read_bytes() if t==0 else None)
        cache.job(f'check37-{t}',[cache.compile('check37'),t],stdin=path,out=checks[t])
        all37.append(path)
    import six37
    six37.subset(all37)
    print('All 13 length-37 splits and both length-nine enumerations agree.')
    return all37


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path,default=ROOT/'.replay'/'exact')
    p.add_argument('--workers',type=int,default=1,
                   help='concurrent ranges in the different-action test')
    selections=('proof','catalog','descent','closest','paley','lifts','masks','binary-lines','disagreement-actions','mask-lifts','exchange-lifts','symmetric-parity','core','phases','inversion','inversion-more','powers','even-powers','cross-powers','quad111','quad333','diagonal','four-orbits','quartic-power','six-lifts','graph-lifts','mixed-ten','paley-ten','rank-three','rank-even','columns','row37','row-assembly','ternary','five','eight-templates','column-phases','distinct','orthogonal','extra','lag-reflections','one-sign','one-affine','one-moving','one-divisors','one-primitive','choices','skew','traces','circle','conics','circle-quadratics','split-characters','trace-colors','circle-lifts','rotation','inverted','profiles','quartic','three-partner','correlations','erased-three','transfer','all')
    for name in selections:
        p.add_argument('--'+name,action='store_true')
    args=p.parse_args()
    if args.workers<1:p.error('--workers must be positive')
    from verify import verify
    verify()
    if not any(getattr(args,name.replace('-','_')) for name in selections):
        return
    state=Replay(args.cache)
    if args.proof or args.all:
        proof(state)
    paths=None
    if args.catalog or args.distinct or args.orthogonal or args.extra or args.lag_reflections or args.one_affine or args.one_moving or args.skew or args.all:
        paths=catalog(state)
    if args.distinct or args.all:
        import distinct
        distinct.replay(state,paths,args.workers)
    if args.orthogonal or args.extra or args.lag_reflections or args.all:
        import orthogonal
        orthogonal.replay(state,paths)
    if args.extra or args.all:
        import orthogonal_extra
        orthogonal_extra.replay(state,paths)
    if args.lag_reflections or args.all:
        import lag_reflections
        lag_reflections.replay(state,paths,args.extra or args.all)
    if args.binary_lines or args.all:
        import binary_lines
        binary_lines.replay(state)
    if args.one_sign or args.all:
        import one_cases
        one_cases.verify(state)
    if args.one_affine or args.all:
        import one_affine
        one_affine.verify(state,paths)
    if args.one_moving or args.all:
        import one_screen
        one_screen.replay(state,paths)
    if args.one_primitive or args.all:
        import one_primitive
        one_primitive.replay(state)
    elif args.one_divisors:
        import one_divisors
        one_divisors.replay(state)
    if args.traces or args.all:
        import traces
        traces.replay(state)
        import trace_audit
        trace_audit.replay(state)
    if args.rank_three or args.all:
        import rank_three
        rank_three.verify(state)
    if args.rank_even or args.all:
        import rank_even
        rank_even.verify(state)
    if args.rotation or args.all:
        import rotation
        rotation.replay(state)
    if args.circle or args.all:
        import circle,check_circle
        check_circle.verify()
        circle.replay(state)
    if args.circle_quadratics or args.all:
        import circle_quadratics
        circle_quadratics.replay(state)
    if args.conics or args.all:
        import conics
        conics.verify(state)
    if args.split_characters or args.all:
        import split_characters
        split_characters.verify(state)
    if args.circle_lifts or args.all:
        import circle_lifts
        circle_lifts.verify(state)
    if args.trace_colors or args.all:
        import linear_trace,check_trace_color
        linear_trace.replay(state)
        check_trace_color.run()
    if args.skew or args.all:
        import skew
        skew.replay(state,paths)
    if args.choices or args.all:
        import choices
        choices.replay(state)
        import four_swaps
        four_swaps.replay(state)
    if args.descent or args.all:
        import mixed,classified,reflection
        symbols=mixed.replay(state)
        classified.replay(state)
        reflection.replay(state,symbols)
    if args.paley or args.all:
        import paley_check,census
        paley_check.replay(state)
        census.replay(state)
        census.replay(state,census.GRAPH)
    if args.lifts or args.all:
        import lift_check,twisted_lifts
        lift_check.replay(state)
        twisted_lifts.replay(state)
    if args.masks or args.all:
        import runs
        runs.replay(state)
    if args.disagreement_actions or args.all:
        import disagreement_actions
        disagreement_actions.verify(state)
    if args.symmetric_parity or args.all:
        import symmetric_parity
        symmetric_parity.replay(state)
    if args.exchange_lifts or args.all:
        import exchange_lifts
        exchange_lifts.replay(state)
    if args.mask_lifts or args.all:
        import mask_lifts
        mask_lifts.replay(state)
    if args.core or args.all:
        import core
        core.replay(state)
    if args.phases or args.all:
        import phases,axes
        phases.replay(state)
        axes.replay(state)
    if args.transfer or args.all:
        import transfer
        transfer.replay(state,paths)
    if args.erased_three or args.all:
        import erased_three
        erased_three.replay(state)
    if args.correlations or args.all:
        import correlations
        correlations.replay(state)
    if args.three_partner or args.all:
        import three_partner,check_three_words
        three_partner.replay(state)
        check_three_words.run()
    if args.quartic or args.all:
        import quartic
        quartic.replay(state)
    if args.profiles or args.all:
        import check_profile_quadratics
        check_profile_quadratics.main()
    if args.inverted or args.all:
        import inverted
        inverted.replay(state)
    if args.inversion or args.all:
        import inversion
        inversion.replay(state)
    if args.inversion_more or args.all:
        import inversion_more
        inversion_more.verify(state)
    if args.powers or args.all:
        import power
        power.replay(state)
    if args.even_powers or args.all:
        import even_powers
        even_powers.replay(state)
    if args.cross_powers or args.all:
        import cross_powers
        cross_powers.replay(state)
    if args.quad111 or args.all:
        import quad111
        quad111.verify(state)
    if args.quad333 or args.all:
        import quad333
        quad333.verify(state)
    if args.diagonal or args.all:
        import diagonal
        diagonal.verify(state)
    if args.four_orbits or args.all:
        import check_four_orbits
        check_four_orbits.replay(state)
    if args.quartic_power or args.all:
        import check_quartic_power
        check_quartic_power.run()
    if args.six_lifts or args.all:
        import six_lifts
        six_lifts.verify()
        six_lifts.replay(state)
    if args.graph_lifts or args.all:
        import graph_lifts
        graph_lifts.replay(state)
    if args.mixed_ten or args.all:
        import mixed_ten
        mixed_ten.verify()
        mixed_ten.replay(state)
    if args.paley_ten or args.all:
        import paley_ten
        paley_ten.replay(state)
    if args.row_assembly or args.all:
        import row_assembly
        row_assembly.replay(state)
    if args.row37 or args.all:
        import row37
        row37.replay(state)
    if args.columns or args.all:
        import columns
        columns.replay(state)
    if args.ternary or args.all:
        import ternary,unitary_counts
        ternary.verify(state)
        unitary_counts.verify(state)
    if args.five or args.all:
        import residue_five
        residue_five.verify(state)
    if args.eight_templates or args.all:
        import eight_templates
        eight_templates.verify(state)
    if args.column_phases or args.all:
        import column_phases
        column_phases.verify(state)
    if args.closest or args.all:
        state.python('closest',EVIDENCE/'separation.json',expected='closest.txt',
                     inputs=[EVIDENCE/'separation.json'])
    print('Selected exhaustive calculations completed and checked.')


if __name__=='__main__':
    main()
