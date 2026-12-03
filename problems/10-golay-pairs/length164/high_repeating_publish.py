"""Clean-checkout verification for repeating and missing-residue computations.

Default: compile fresh binaries, compare bounded outputs to bundled full logs,
then replay both complete receipts. --recompute reruns the full enumerations.
Generated binaries, inputs and reports stay under length164/.run/publication.
"""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

from high_repeating import inputs
from residue_four import generate

HERE=Path(__file__).resolve().parent
WORK=HERE/'.run/publication'


def command(args,**kwargs):
    return subprocess.run(list(map(str,args)),check=True,**kwargs)


def records(text,limit=None):
    return {line for line in text.splitlines() if line.startswith('pair ')
            and (limit is None or int(line.split()[2])<limit)}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--recompute',action='store_true')
    args=cli.parse_args();WORK.mkdir(parents=True,exist_ok=True)
    compiler=os.environ.get('CXX','c++')
    data={'high_repeating':inputs()}
    rows=[]
    for empty in (1,2,3):
        for i in (0,3):
            (a,ds),_=generate(empty,i,3-i)
            rows.append(' '.join([str(empty*10+i),str(len(ds)),f'{a:x}',*[f'{v:x}' for v in ds]]))
    data['residue_four']='\n'.join(rows)+'\n'
    for name,source in data.items():
        command([compiler,'-O3','-std=c++17',HERE/(name+'.cpp'),'-o',WORK/name])
        (WORK/(name+'.inputs')).write_text(source)
        result=command([WORK/name,0,4096],input=source,text=True,capture_output=True)
        bundled=gzip.open(HERE/(name+'.full.txt.gz'),'rt').read()
        assert records(result.stdout)==records(bundled,4096),name
        (WORK/(name+'.control.txt')).write_text(result.stdout)
        log=HERE/(name+'.full.txt.gz')
        if args.recompute:
            log=WORK/(name+'.full.txt')
            with log.open('w') as out:
                command([WORK/name,0,1048576 if name=='high_repeating' else 0],input=source,text=True,stdout=out)
        checker='high_repeating_audit.py' if name=='high_repeating' else 'residue_four_review.py'
        command([sys.executable,HERE/checker,'--log',log,'--output',WORK/(name+'.audit.json')],stdout=subprocess.DEVNULL)
        print(name, 'full counts, partners and signs verified',flush=True)
    # Same compiled partition code at length10 must recover an actual positive
    # selector pair. Only width constants change, no rank logic changes.
    control=(HERE/'residue_four.cpp').read_text().replace('constexpr int n = 164;','constexpr int n = 10;').replace('constexpr Bits ones{{~Word(0),~Word(0),0xfffffffffULL}};','constexpr Bits ones{{1023,0,0}};')
    (WORK/'positive10.cpp').write_text(control)
    command([compiler,'-O3','-std=c++17',WORK/'positive10.cpp','-o',WORK/'positive10'])
    result=command([WORK/'positive10',0,0],input='0 0 2f\n',text=True,capture_output=True)
    assert 'pair 0 0 0x2f 0x57' in result.stdout
    print('fresh compiled positive length10 control verified',flush=True)
