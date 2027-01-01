"""Prepare an isolated public checkout for the optional Lean 4.37 check.

Call with --prepare only after cloning the revision documented in
compare_joint.py. Fetch the exact published dependency revisions with
shallow checkouts. Without --prepare this only lists the Mathlib roots
needed for the joint theorem, Horn solver and worked examples.
"""
import argparse
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from compare_joint import REV

MANIFEST = '3bdc14ee130e1cc3696b90618ef07a5c386bdfb4f8743da611e910a8771f770a'
IMPORT = re.compile(r'^(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([\w.]+)\b', re.M)


def git(where, *args):
    return subprocess.check_output(['git', '-C', str(where), *args], text=True).strip()


def packages(root, fetch):
    if git(root,'rev-parse','HEAD') != REV or git(root,'status','--porcelain'):
        raise ValueError('Use an unmodified checkout of '+REV)
    data = (root/'lake-manifest.json').read_bytes()
    if sha256(data).hexdigest()!=MANIFEST:
        raise ValueError('Unexpected package manifest')
    base = root/'.lake'/'packages'
    for pkg in json.loads(data)['packages']:
        name = pkg['name'].strip('«»')
        url, rev = pkg['url'], pkg['rev']
        if (not re.fullmatch(r'[\w-]+',name) or not re.fullmatch(r'[0-9a-f]{40}',rev)
                or not re.fullmatch(r'https://github.com/[\w-]+/[\w.-]+',url)):
            raise ValueError(name)
        dest = base/name
        if fetch and not dest.exists():
            dest.mkdir(parents=True)
            git(dest,'init','-q')
            git(dest,'remote','add','origin',url)
            git(dest,'fetch','-q','--no-tags','--depth','1','origin',rev)
            git(dest,'checkout','-q','--detach',rev)
        if not (dest/pkg['configFile']).is_file() or git(dest,'rev-parse','HEAD')!=rev:
            raise ValueError('Missing or mismatched checkout for '+name)
    return base


def mathlib(root, base):
    sources = {'MapFolding':root,'Cslib':base/'cslib',
               'CslibFrontier':base/'cslib-frontier'}
    todo = deque(['MapFolding.'+m for m in
                  ('Abstract','FastCorrectness','FastCost','HornCorrectness','NenwsGluing')])
    seen = set()
    while todo:
        name = todo.popleft()
        if name in seen:
            continue
        seen.add(name)
        owner = name.split('.')[0]
        if owner in sources:
            text = (sources[owner]/(name.replace('.','/')+'.lean')).read_text()
            todo.extend(IMPORT.findall(re.sub(r'/-.*?-/','',text,flags=re.S)))
    return sorted(m for m in seen if m.startswith('Mathlib.'))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('joint',type=Path)
    parser.add_argument('--prepare',action='store_true',
                        help='fetch missing pins into the checkout’s .lake/packages')
    args = parser.parse_args()
    top = args.joint.resolve()
    print(*mathlib(top,packages(top,args.prepare)),sep='\n')
