"""Rebuild the complete local ten-term obstruction for the two archived seeds."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
SEEDS={'dps':'baseline48.json','cloudroom':'alternative/cloudroom-shear-2.json'}

def run(*args,**options):
    return subprocess.run(args,cwd=ROOT,check=True,**options)

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--seed',choices=SEEDS)
    args=parser.parse_args()
    labels=[args.seed] if args.seed else list(SEEDS)
    build=ROOT/'.ten-build'
    build.mkdir(exist_ok=True)
    compiler=os.environ.get('CXX','c++')
    census=build/'enumerate'
    scan=build/'exterior-scan'
    for source,executable in [('seven.cpp',census),('exterior_scan.cpp',scan)]:
        run(compiler,'-O3','-std=c++17',source,'-o',executable)
    for label in labels:
        seed=SEEDS[label]
        nine=build/f'{label}-nine.txt'
        ten=build/f'{label}-ten.txt'
        hard=build/f'{label}-hard.txt'
        run(sys.executable,'verify.py',seed,'--max-terms','48')
        run(sys.executable,'eight_census.py',census,seed,nine,'--width','9')
        run(sys.executable,'eight_census.py',census,seed,ten,'--width','10','--nine-input',nine)
        with ten.open() as handle:
            assert sum(1 for _ in handle)==67784
        inputs=run(sys.executable,'exterior_input.py',seed,stdout=subprocess.PIPE).stdout
        with hard.open('wb') as out:
            run(scan,'10','60',ten,input=inputs,stdout=out)
        run(sys.executable,'eight_certify.py',seed,hard,'--size','10','--expected','64','--label',label+'-hard')
        transcript=(ROOT/f'ten-{label}-hard-certify.txt').read_text()
        summary=json.loads(transcript[transcript.index('{'):])
        assert summary['unresolved']==0 and summary['subsets']==64
        assert summary['census_sha256']==sha256(hard.read_bytes()).hexdigest()
        print(label,'all ten-term residuals have rational rank ten',flush=True)

if __name__=='__main__':
    main()
