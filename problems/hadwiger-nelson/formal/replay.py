"""Check and unpack the family 158 sources. No downloads in the default mode."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE/'sources.json').read_text())
BUNDLE = HERE/'family158.zip'
SHA256 = '2be41dac9bfb133b1374b3069cedff60acb92ce781d61bbf710e3447ef73bc8a'
PAPER = PIN['manuscript'] + '/build/verification/'
TOOLCHAIN = 'leanprover/lean4:v4.34.1'
BOOK = '324bc7e6d775d54181056b4c941c84b30d8bca23332ea625edab9d39e11768bc'


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_archive():
    require(sha(BUNDLE.read_bytes()) == SHA256, 'family158.zip checksum mismatch')
    with zipfile.ZipFile(BUNDLE) as z:
        names = z.namelist()
        require(len(names) == len(set(names)) == 1266, 'archive layout mismatch')
        for name in names:
            p = PurePosixPath(name)
            require(not p.is_absolute() and '..' not in p.parts and str(p) == name
                    and (name.startswith('lean/') or name.startswith(PAPER)), name)
        files = {name: z.read(name) for name in names}
    for name, expected in PIN['files'].items():
        if name.startswith(('lean/', PAPER)):
            require(sha(files[name]) == expected, name)
    require(files['lean/lean-toolchain'].decode().strip() == TOOLCHAIN, 'wrong Lean')
    count = 0
    for line in files[PAPER+'original.sha256'].decode().splitlines():
        digest, name = line.split()
        require(sha(files[PAPER+name]) == digest, name)
        count += 1
    require(count == 30, 'missing paper input')
    print('Verified archive and 30 paper inputs at', PIN['commit'], flush=True)
    return files


def check_transcript(files, log):
    """Match the complete program trace and results, excluding host metadata."""
    reference = files[PAPER+'verification.log'].decode().splitlines()
    lines = log.splitlines()
    begin = '+ export PYTHONHASHSEED=0'
    def execution(rows):
        require(rows.count(begin) == 1 and rows.count('OK') == 1, 'missing or repeated run')
        return rows[rows.index(begin):rows.index('OK')+1]
    require(execution(lines) == execution(reference), 'paper verification trace differs')
    before, after = lines[:lines.index(begin)], lines[lines.index('OK')+1:]
    for entry in files[PAPER+'original.sha256'].decode().splitlines():
        tag = entry.split()[1]+': OK'
        require(before.count(tag) == after.count(tag) == 1, 'missing digest check for '+tag)
    require(lines[-2] == BOOK+'  book' and lines[-1].split() == ['10100346','book'],
            'unexpected paper certificate digest or size')
    print('Matched the saved paper trace, both input checks and certificate digest')


def compare_statement(files):
    """Compare the actual source declarations, without importing the challenge."""
    goal = files['lean/ComparatorChallenges/PlaneColoring.lean'].decode()
    proof = files['lean/OAI/Geometry/PlaneColoring/Erdos508.lean'].decode()
    def header(text):
        start = text.index('namespace SimpleGraph')
        theorem = text.index('theorem HadwigerNelsonProblem :', start)
        stop = text.index(':= by', theorem)
        return text[start:stop]
    target = header(goal)
    require(header(proof).replace('open scoped SimpleGraph\n','') == target,
            'statement text differs from the challenge')
    require('Adj x y := Dist.dist x y = 1' in target and
            'UnitDistancePlaneGraph Set.univ' in target and
            'def HadwigerNelsonProblem.answer : ℕ∞ := 7' in target,
            'unexpected unit graph or answer')
    print('Matched the graph, answer and theorem source against the comparison target')


def audit_imports(files):
    """Source inventory only. The Lean kernel is the proof checker."""
    prefix = 'OAI.Geometry.PlaneColoring.'
    jobs = {prefix + x for x in ['Band.CertificateData', 'Parity.Verified.Jobs',
            'Pipes.CertRaw.Jobs', 'Sixfold.Cut.Jobs', 'Sixfold.TileVerified.Jobs']}
    # External roots used only by the generated Lean jobs. A traversal
    # from the theorem alone cannot see the relational compiler.
    emitted = {'OAI.Tactic.RelationalAlgebra.Compiler.Compile',
               prefix+'Parity.Verified.Setup', prefix+'Pipes.CertRaw.Setup',
               prefix+'Sixfold.TileVerified.Setup'}
    todo = {prefix+'Erdos508'} | emitted
    seen = set()
    generated = set()
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        if m in jobs:
            generated.add(m)
            continue
        require(m.startswith('OAI.'), 'unexpected module '+m)
        source = files['lean/'+m.replace('.','/')+'.lean'].decode()
        seen.add(m)
        for dep in re.findall(r'^\s*(?:(?:public|private|all|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',
                              source, re.M):
            if dep.split('.')[0] in {'Mathlib', 'Lean', 'Std', 'Init'}:
                continue
            require(not dep.startswith('ComparatorChallenges'), 'comparison imported')
            todo.add(dep)
    require(generated == jobs, 'unexpected set of generated imports')
    require({prefix+x for x in ['Main', 'Transfer.StationaryLabelField',
            'StationaryLawObstruction', 'Seven']} <= seen, 'missing theorem dependency')
    print(len(seen), 'OAI modules from the theorem and generator roots,',
          len(generated), 'generated imports, no challenge import')


def compare(files, root):
    commit = subprocess.check_output(['git', '-C', root, 'rev-parse', 'HEAD'], text=True).strip()
    require(commit == PIN['commit'], 'checkout is not the specified revision')
    # Git uses one hash per blob, independent of the ZIP compressor.
    names = list(files)
    verified = set()
    for i in range(0, len(names), 160):
        tree = subprocess.check_output(['git','-C',root,'ls-tree','-r','HEAD','--',
                                       *names[i:i+160]],text=True)
        for row in tree.splitlines():
            head, name = row.split('\t')
            data = files[name]
            oid = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
            require(head.split()[2] == oid, name)
            verified.add(name)
    require(verified == set(files), 'missing Git files')
    for name, digest in PIN['files'].items():
        require(sha((root/name).read_bytes()) == digest, name)
    print('Matched', len(verified), 'Git objects and', len(PIN['files']), 'source digests')


def configure(source, target):
    """Keep the upstream generator and proof rules, trimming unrelated packages."""
    s = (source / 'lakefile.lean').read_text()
    header = s[:s.index('require «fixed-point-theorems»')]
    rules = s[s.index('require mathlib from git'):s.index('-- Keep the preserved challenge sources')]
    # None of the proof sources or generator code changes. The original
    # repository also has packages for unrelated formalizations.
    project = ("-- Family 158 subset of OpenAI's lakefile.lean (Apache 2.0).\n"
               "-- Unrelated dependency declarations and patch hooks removed.\n" + header + rules)
    deps = json.loads((source / 'lake-manifest.json').read_text())
    names = {'mathlib', 'plausible', 'LeanSearchClient', 'importGraph',
             'proofwidgets', 'aesop', 'Qq', 'batteries', 'Cli'}
    deps['packages'] = [p for p in deps['packages'] if p['name'] in names]
    if {p['name'] for p in deps['packages']} != names:
        raise ValueError('incomplete dependency set')
    outputs = {'lakefile.lean': project.encode(),
               'lake-manifest.json': (json.dumps(deps, indent=2)+'\n').encode(),
               'lean-toolchain': (source / 'lean-toolchain').read_bytes()}
    for name, data in outputs.items():
        p = target / name
        if p.exists() and p.read_bytes() != data:
            raise ValueError('different build file already exists: '+str(p))
        if not p.exists():
            p.write_bytes(data)


def materialize(files, target):
    """Make a separate build copy and preserve a prior matching build."""
    orig = target/'source'
    work = target/'family158'
    copies = {}
    for name, data in files.items():
        copies[orig/name] = data
        if name.startswith('lean/') and name not in {'lean/lakefile.lean','lean/lake-manifest.json'}:
            copies[work/name[5:]] = data
    for path, data in copies.items():
        if path.exists():
            require(path.is_file() and path.read_bytes() == data, 'changed source '+str(path))
    for path, data in copies.items():
        if not path.exists():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    configure(orig/'lean', work)
    print('Build directory', work, flush=True)
    return work, orig/PAPER


def lean(work, cache, comparator):
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    env.pop('PYTHONOPTIMIZE', None)
    env.setdefault('LEAN_NUM_THREADS', '4')
    env.setdefault('OAI_PLANE_COLORING_JOBS', '1')
    def run(args, get=False, **kw):
        return subprocess.run(args, env=env, cwd=work, check=True, text=True,
                              stdout=subprocess.PIPE if get else None, **kw).stdout
    version = run(['lean','--version'], True)
    print(version.strip(), flush=True)
    require('version 4.34.1,' in version, 'incorrect toolchain')
    run(['rustc','--version'])
    if cache:
        run(['lake','exe','cache','get'])
    run(['lake','build','+OAI.Geometry.PlaneColoring.Erdos508'])
    paths = run(['lake','env','printenv','LEAN_PATH'], True).strip().split(os.pathsep)
    lib = (work/'.lake/build/lib/lean').resolve()
    deps = [p for p in paths if p and (work/p).resolve() != lib]
    require(len(deps) < len(paths) and any((work/p).resolve() == lib for p in paths if p),
            'must isolate the proof from the reference')
    with tempfile.TemporaryDirectory(dir=work, prefix='interface-') as td:
        tmp = Path(td)
        for source in [HERE.parent/'lean/FiniteWitness.lean', HERE/'Resolution.lean']:
            shutil.copyfile(source, tmp/source.name)
        env['LEAN_PATH'] = os.pathsep.join([td, *paths])
        run(['lean', '-R', td, '-o', str(tmp/'FiniteWitness.olean'), str(tmp/'FiniteWitness.lean')])
        output = run(['lean', '-R', td, str(tmp/'Resolution.lean')], True)
        print(output, end='')
        require('sorryAx' not in output and 'declaration uses' not in output, 'proof placeholder')
        expected = ['PlaneSix.six_fails', 'PlaneSix.seven_works', 'PlaneSix.exact_chromatic_number',
                    'PlaneSix.finite_seven', 'PlaneSix.finite_marginal_test',
                    'Erdos508.HadwigerNelsonProblem']
        for name in expected:
            m = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
            require(m is not None and {v.strip() for v in m.group(1).split(',')} <=
                    {'propext','Classical.choice','Quot.sound'}, 'check axioms of '+name)
        if comparator:
            env['LEAN_PATH'] = os.pathsep.join(deps)
            ref = tmp/'trusted'
            mod = 'ComparatorChallenges/PlaneColoring'
            (ref/'ComparatorChallenges').mkdir(parents=True)
            run(['lean','-DautoImplicit=false','-o',str(ref/(mod+'.olean')),mod+'.lean'])
            env.pop('LEAN_PATH', None)
            run(['con-leche','--verified','--olean','--compare','--jobs=2','--progress=30s',
                 '--trusted-search-path='+os.pathsep.join([str(ref),*deps]),
                 '--search-path='+str(lib),'--constant=Erdos508.HadwigerNelsonProblem',
                 '--','ComparatorChallenges.PlaneColoring','OAI.Geometry.PlaneColoring.Erdos508'])


def paper(sources):
    """Use a disposable copy because verify.sh writes its own binaries and book."""
    with tempfile.TemporaryDirectory(dir=sources.parent,prefix='test-') as td:
        copy = Path(td)/'verification'
        shutil.copytree(sources,copy)
        env = os.environ.copy()
        env.pop('PYTHONOPTIMIZE',None)
        env['PYTHONDONTWRITEBYTECODE'] = '1'
        env['PYTHONUNBUFFERED'] = '1'
        last = ''
        with subprocess.Popen(['bash','verify.sh'],cwd=copy,env=env,stdout=subprocess.PIPE,
                              text=True) as job:
            for line in job.stdout:
                print(line, end='', flush=True)
                if line.strip():
                    last = line.strip()
            require(job.wait() == 0 and last == 'OK', 'incomplete verification')
        for line in (sources/'original.sha256').read_text().splitlines():
            digest, name = line.split()
            require(sha((copy/name).read_bytes()) == digest, 'changed input '+name)
        require(sha((copy/'book').read_bytes()) == BOOK, 'different book')
        print('Validated book', BOOK)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compare', type=Path, help='compare to a pinned Git checkout')
    parser.add_argument('--work', type=Path, help='extract into a dedicated directory')
    for option in ('lean','cache','comparator','paper','ribbon'):
        parser.add_argument('--'+option, action='store_true')
    args = parser.parse_args()
    if (args.cache or args.comparator) and not args.lean:
        parser.error('--cache and --comparator require --lean')
    if (args.paper or args.lean or args.ribbon) and args.work is None:
        parser.error('please give a separate --work path')
    files = read_archive()
    audit_imports(files)
    compare_statement(files)
    check_transcript(files, (HERE/'paper-replay.txt').read_text())
    if args.compare:
        compare(files, args.compare.resolve())
    if args.work:
        work, proof = materialize(files, args.work.resolve())
        if args.lean:
            lean(work, args.cache, args.comparator)
        if args.paper:
            paper(proof)
        if args.ribbon:
            subprocess.run([sys.executable,'-B',HERE/'independent/ribbon_check.py',proof],
                           cwd=work.parent,check=True)


if __name__ == '__main__':
    main()
