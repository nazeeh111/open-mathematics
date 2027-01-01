"""Check the module list, theorem counts and transcript of a joint kernel replay.

Run with no arguments for the published extract, or pass the log of a
fresh verify-two-rows.sh run. This checks the accounting. Only rerunning
Lean checks the proofs.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

HOME = Path(__file__).resolve().parent
ROOT = HOME.parent
LEAN = ROOT / 'lean'
EVIDENCE = HOME / 'evidence'


def require(value, message):
    if not value:
        raise ValueError(message)


def imports(name):
    source = (LEAN / (name+'.lean')).read_text()
    for dep in re.findall(r'^import\s+([\w.]+)', source, re.M):
        if dep.split('.')[0] not in {'Lean','Std','Init'}:
            yield dep


def expected():
    modules = set()

    def visit(name):
        if name in modules:
            return
        modules.add(name)
        for dep in imports(name):
            visit(dep)

    for name in imports('GridHardnessAudit'):
        visit(name)
    base = len(modules)
    script = (ROOT / 'verify-two-rows.sh').read_text()
    additions = re.search(r"^modules='([^']+)'$",script,re.M)[1].split()
    for name in additions:
        require(name not in modules, 'repeated module '+name)
        require(set(imports(name)) <= modules, 'late dependency of '+name)
        modules.add(name)
    must_see = {'ConsecutiveRanks','ArticleExamples','TwoRows','FlatChart','ExactVisits','PhysicalClassification',
                'ClassificationTwo','MachineCompleteness','HeightLanguage','CyclicChart',
                'RAMCubic','RAMSafety','RAMExact','MapClassification','GroupedInput',
                'MapFrame','FramedMap','FrameCompiler','FrameDichotomy'}
    require(must_see <= modules, 'missing central theorem')
    return modules, base


def manifest():
    modules, _ = expected()
    extra = {'TwoRowCLI','RAMCheck','FormatCLI','GridHardnessAudit','CheckGuardLRAT','KernelReplay',
             'CompileCases','VerifyWitness','ExportSAT','CompileGrid','BoundaryQueries'}
    names = {'lean/'+m+'.lean' for m in modules | extra}
    names.update(['lean/lean-toolchain','lean/GridHardnessAxioms.txt',
                  'verify-grid.sh','verify-two-rows.sh','grid-hardness.tex',
                  'closure.py','page_shell.py','strip_join.py','changing_page.py',
                  'check_two_rows.py'])
    for folder in ['reduction','boundary','two-row/checks','two-row/figures','two-row/joint']:
        for f in (ROOT/folder).iterdir():
            if f.suffix in {'.py','.json','.gz','.in','.js','.html','.cpp','.hpp','.cjs','.sh'} and f.is_file():
                names.add(str(f.relative_to(ROOT)))
    return ''.join(sha256((ROOT/n).read_bytes()).hexdigest()+'  '+n+'\n' for n in sorted(names))


def audit(text):
    expected_names, base = expected()
    lines = text.splitlines()
    require(not any(re.search('sorryAx|PANIC at|uncaught exception|: error:',s) for s in lines),
            'unacceptable diagnostic in the build log')
    items = re.findall(r'^Rechecking (\w+) \((\d+) declarations\)$', text, re.M)
    seen = {name for name, _ in items}
    require(len(items)==len(seen), 'a module occurs twice')
    require(seen==expected_names, 'module mismatch '+repr(sorted(seen ^ expected_names)))
    require(lines.count('Checked the Lean executable on 13 inputs.')==1, 'missing executable test')
    require(lines.count('Compared both Lean charts on 131071 bit strings of lengths 0 through 16')==1,
            'missing physical comparison for one of the charts')
    require(lines.count('Rejected 56173 malformed lengths')==1, 'missing malformed inputs')
    require(lines.count('Checked word sizes, operation counts and physical answers on 8 inputs.')==1,
            'missing finite-word comparison')
    require(lines.count("'Morgan.Chart.RAM.parser_range' does not depend on any axioms")==1,
            'missing closed range calculation')
    require(lines.count('Checked both input layouts on 14637 maps and rejected 10 malformed commands.')==1,
            'missing label permutation test')
    require(lines.count('Checked 71507 framed commands, including all 16383 short strings.')==1,
            'missing framing test')
    for name in ['TwoRows.recognition','TwoRows.work','TwoRows.schedule',
                 'TwoRows.classification','TwoRows.finite_decision',
                 'TwoRows.finite_classification','TwoRows.Examples.deleting_ray',
                 'Morgan.Chart.Flat.correct','Morgan.Chart.Flat.layout',
                 'Morgan.Chart.Flat.payload','Morgan.Chart.Flat.word_bound',
                 'Morgan.Chart.RAM.decision','Morgan.Chart.RAM.Program.finite_eq',
                 'Morgan.Chart.RAM.Program.raw_steps','Morgan.Chart.RAM.recognition',
                 'Morgan.Chart.RAM.Program.write_address','Morgan.Chart.RAM.all_blocks',
                 'Morgan.Chart.RAM.block_counts','Morgan.Chart.RAM.count',
                 'TwoRows.same_decision','TwoRows.column_bounds','TwoRows.dichotomy',
                 'MapFormats.ungroup','MapFormats.regroup','MapFormats.same_ranks',
                 'MapFormats.record_iff','MapFormats.convert_iff','MapFormats.round_trip',
                 'MapFormats.grouped_two','MapFormats.grouped_three','MapFormats.read_write',
                 'MapFormats.write_iff','MapFormats.read_iff','MapFormats.conversions',
                 'MapFormats.interreduce','MapFormats.framed_two','MapFormats.framed_three',
                 'MapFormats.framed_collapse','MapFormats.both_encodings']:
        row = next((s for s in lines if s.startswith("'"+name+"' depends on axioms: ")), '')
        require(row and set(row.split('[')[-1].strip(']').split(', ')) <=
                {'propext','Classical.choice','Quot.sound'}, 'axiom list for '+name)
    reports = re.findall(
        r'^Kernel replay passed for (\d+) declarations in (\d+) modules, including (\d+) theorems\.$',
        text,re.M)
    require(len(reports)==1, 'expected exactly one joint replay')
    declarations, modules, theorems = map(int,reports[0])
    require(modules==len(seen) and declarations==sum(int(x) for _,x in items),
            'replay totals disagree')
    require(0<theorems<=declarations, 'bad theorem count')
    require(f'Dependencies checked for all {theorems} theorem declarations in {modules} project modules.'
            in lines, 'theorem count disagrees with the audit')
    ax = [s for s in lines if s.startswith('Combined dependencies: #[')]
    require(ax and set(ax[-1].split('[')[-1].strip(']').split(', '))==
            {'propext','Classical.choice','Quot.sound'},'dependency set')
    print(f'{base} base modules and {modules-base} additions, {modules} total.')
    print(f'{declarations} logical declarations, including {theorems} theorems.')
    print('The replay covers the complete build list.')


if __name__=='__main__':
    if sys.argv[1:]==['--manifest']:
        print(manifest(),end='')
    else:
        saved = EVIDENCE/'inputs.sha256'
        require(saved.read_text()==manifest(), 'the pinned inputs changed')
        path = Path(sys.argv[1]) if len(sys.argv)>1 else EVIDENCE/'kernel.txt'
        audit(path.read_text())
