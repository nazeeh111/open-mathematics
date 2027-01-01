"""Compare the actual joint Horn implementation with the interval test.

Build the public joint checkout first, as described in joint-replay.md.
No proof source in that checkout is changed. This second test uses
the joint library and its native encoder under its own Lean version.
"""
from argparse import ArgumentParser
from itertools import product
import os
from pathlib import Path
import subprocess
import sys

from compare_joint import definitions, HERE, REV, ROOT

sys.path.insert(0, str(HERE.parent/'checks'))
from check import enumerate_stacks
from compare_formats import convert
from cubic import accepts, compass


def six_columns():
    # Generate the raw words without using the compass-to-label recurrence.
    # Fix the first seam to valley. Complements reverse the entire stack.
    _, orders = enumerate_stacks(6)
    flip = str.maketrans('01','10')
    samples = {}
    for assignment in product('01', repeat=16):
        raw = ''.join(assignment)
        if raw[1]!='1':
            continue
        word = compass(raw)
        if word is None:
            continue
        grouped = convert(2, 6, raw)
        physical = raw in orders or raw.translate(flip) in orders
        if physical!=accepts(raw) or word in samples:
            raise ValueError((word,raw,physical))
        samples[word] = (grouped,physical)
    if len(samples)!=1024 or sum(v for _,v in samples.values())!=982:
        raise ValueError('incomplete six-column census')
    return samples


def compare(samples, lines):
    full = set()
    for (word,(_,folds)), line in zip(samples.items(), lines, strict=True):
        label, method, result = line.split()
        if label!=word or result!=str(folds).lower() or method not in ('short','search'):
            raise ValueError((word,folds,line))
        if method=='search':
            full.add(word)
            print('Full Horn search',word,result)
    needed = {a+'E'+b+'W'+c for a,b,c in product('NS',repeat=3)}
    if full!=needed or {word for word in full if not samples[word][1]}!={'NESWN','SENWS'}:
        raise ValueError('unexpected set requiring the full search')
    print('Matched 1024 normalized six-column maps, 982 folds and 42 rejections.')
    print('The eight full searches included six folds and two rejections.')


def run(repo, out):
    if subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()!=REV:
        raise ValueError('wrong joint revision')
    definitions(repo)
    out.mkdir(parents=True)
    def lake(*args):
        return subprocess.check_output(['lake','env',*args],cwd=repo,text=True).strip()
    lean = Path(lake('lean','--print-prefix'))/'bin'/'lean'
    paths = [str(out)]
    paths.extend(str((repo/p).resolve()) for p in lake('printenv','LEAN_PATH').split(os.pathsep) if p)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(paths),LEAN_NUM_THREADS='1')
    cmd = [str(lean),'-j1','-M12288','-DwarningAsError=true']
    modules = ['MapFrame','JointPredicate','SharedCode','Filtered','CheckEncoding']
    for name in modules+['SixColumns','NativeReplay']:
        target = out/(name+'.lean')
        if name=='JointPredicate':
            target.write_text('import MapFolding.Abstract\n')
        elif name=='MapFrame':
            target.write_bytes((ROOT/'lean'/'MapFrame.lean').read_bytes())
        else:
            target.write_bytes((HERE/(name+'.lean.in')).read_bytes())
        if name in modules:
            subprocess.run([*cmd,'-o',name+'.olean',target.name],
                           check=True,env=env,cwd=out)
    subprocess.run([*cmd,'--run','NativeReplay.lean',*modules],check=True,cwd=out,env=env)
    samples = six_columns()
    data = ''.join(x+'\n' for x,_ in samples.values())
    result = subprocess.run([*cmd,'--run','SixColumns.lean'],input=data,
                            text=True,stdout=subprocess.PIPE,check=True,cwd=out,env=env)
    compare(samples,result.stdout.splitlines())


if __name__=='__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('joint',type=Path)
    ap.add_argument('output',type=Path)
    args = ap.parse_args()
    run(args.joint.resolve(),args.output.resolve())
