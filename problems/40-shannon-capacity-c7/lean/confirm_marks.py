#!/usr/bin/env python3
"""Generate Lean declarations for the final matching arithmetic.

Use the weighted sums and request totals before application of the
multipliers. The finite pair checks and extraction of these sums from the
words are external to these declarations. This program also checks the
source against the independent full expansion when reading a fresh table.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]


def combine(xs):
    if len(xs)==1:return xs[0]
    cut=len(xs)//2
    return '('+combine(xs[:cut])+' + '+combine(xs[cut:])+')'


def make(plan,totals,rows,others=None,tuned=False,previous=None):
    both=others is not None
    size=len(totals["gains"]) if both else 295
    types=36
    if not 0<len(rows)==size<=10000 or len(plan['u'])!=types or len(plan['x'])!=types:
        raise ValueError('shape')
    if len(totals['basis'])!=types+1 or len(totals['demand'])!=types:
        raise ValueError('basis or demand')
    out=['import Init', 'namespace C7.Settlement',
         'set_option maxRecDepth 10000','set_option maxHeartbeats 10000000',
         'set_option exponentiation.threshold 10000',
         'def D : Nat := 10^30','def G : Nat := 10^45']
    names=[]
    def nat(value):
        if type(value) is int and value>=0:return str(value)
        if isinstance(value,str) and hex(int(value,16))==value:return value
        raise ValueError('natural number')
    def theorem(name,stmt):
        names.append(name)
        out.append('theorem '+name+' : '+stmt+' := by decide +kernel')
    out.append('def Z : Nat := '+nat(totals['total']))
    out.append('def base : Nat := '+nat(totals['basis'][0]))
    out.append('def cutoff : Nat := '+nat(plan['numerator']))
    if both:
        lower=3258851288707000000000000000000 if tuned else 3258850451860000000000000000000
        if previous is not None:lower=previous
        theorem('higher',f'{lower} < cutoff ∧ cutoff < 4*D')
        for i,w in enumerate(totals['basis'][1:]):
            out.append(f'def delta{i} : Nat := '+hex(abs(int(w,16))))
        for i,(m,d) in enumerate(others):
            theorem(f'earlier{i}',f'({nat(m)}:Nat)*D^{nat(d)} < cutoff^{nat(d)}')
    else:
        theorem('higher','3258850409347000000000000000000 < cutoff ∧ cutoff < 4*D')
    for i,(u,x,b) in enumerate(zip(plan['u'],plan['x'],totals['demand'],strict=True)):
        out += [f'def u{i} : Nat := '+nat(u),
                f'def x{i} : Nat := '+nat(x),
                f'def B{i} : Nat := '+nat(b)]
    seen=set()
    for n,(s,v,h) in enumerate(rows):
        if (len(h)!=types or len(s)>2 or any(k not in range(types) for k in s)
                or tuple(s) in seen):
            raise ValueError('row')
        seen.add(tuple(s))
        out.append(f'-- Signature {s}')
        if both:
            a='base'+''.join(f' + delta{j}' for j in s if int(totals['basis'][j+1],16)>=0)
            b='0'+''.join(f' + delta{j}' for j in s if int(totals['basis'][j+1],16)<0)
            w=f'D^{2-len(s)}'+''.join(f'*u{j}' for j in s)
            out.append(f'def pos{n} : Nat := ({a})*({w})')
            out.append(f'def neg{n} : Nat := ({b})*({w})')
            f=f'pos{n} - neg{n}'
        elif not s:
            f='base'
        elif len(s)==1:
            f=nat(totals['basis'][s[0]+1])
        else:
            f=f'base*u{s[0]}*u{s[1]}/D^2'
        out.append(f'def c{n} : Nat := '+f)
        out.append(f'def v{n} : Nat := '+nat(v))
        out.append(f'def N{n} : Nat := c{n}*v{n}')
    theorem('normalizer','0 < Z ∧ Z = '+combine([f'N{i}' for i in range(len(rows))]))
    for j in range(types):
        supplied=[f'N{i}' for i,(s,_,_) in enumerate(rows) for k in s if k==j]
        demanded=['c'+str(i)+'*'+nat(h[j]) for i,(_,_,h) in enumerate(rows) if h[j]]
        theorem(f'balance{j}',f'0 < B{j} ∧ 0 < x{j} ∧ 0 < u{j} ∧ B{j} = '+
                combine(supplied)+f' ∧ B{j} = '+combine(demanded))
    for n,((s,v,h),gain) in enumerate(zip(rows,totals['gains'],strict=True)):
        a='Z'+''.join(f'*(D*B{j})' for j in s)
        b=f'(G^{6 if both else 4}*c{n})'+''.join(f'*((B{j}+B{j^1})*x{j})' for j in s)
        out.append(f'def top{n} : Nat := '+a)
        out.append(f'def bot{n} : Nat := '+b)
        condition=f'0 < c{n} ∧ 0 < v{n} ∧ '
        if both:
            condition+=f'c{n}+neg{n} = pos{n} ∧ '
        elif len(s)==2:
            condition+=f'c{n}*D^2 = base*u{s[0]}*u{s[1]} ∧ '
        f=nat(gain)
        condition+=(f'0 < bot{n} ∧ (10^23:Nat) < {f} ∧ '
                    f'bot{n}*(10^35+{f}) ≤ top{n}*10^35 ∧ '
                    f'top{n}*10^35 < bot{n}*(10^35+{f}+1)')
        theorem(f'gain{n}',condition)
    out.extend('#print axioms '+name for name in names)
    out.append('end C7.Settlement')
    return '\n'.join(out)+'\n',names


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path,help='private build directory')
    p.add_argument('--generate-only',action='store_true')
    versions=p.add_mutually_exclusive_group()
    versions.add_argument('--both',action='store_true',help='first certificate with requests on either side')
    versions.add_argument('--tuned',action='store_true',help='second certificate with the same physical rows')
    versions.add_argument('--select',action='store_true',help='reordered offers')
    versions.add_argument('--inner',action='store_true',help='private partners at internal terminals')
    versions.add_argument('--quartets',action='store_true',help='revised four-entry products')
    versions.add_argument('--ports',action='store_true',help='revised five-letter inputs')
    versions.add_argument('--prices',action='store_true',help='revised policies and prices')
    versions.add_argument('--branches',action='store_true',help='new inputs in selected subtrees')
    versions.add_argument('--shapes',action='store_true',help='different tree shapes')
    versions.add_argument('--products',action='store_true',help='selected unions and new assignments')
    versions.add_argument('--paired',action='store_true',help='two distinguished entries')
    versions.add_argument('--rebalance',action='store_true',help='more groups and new assignments')
    versions.add_argument('--revised',action='store_true',help='five revised joint lists')
    versions.add_argument('--offers',action='store_true',help='additional second marks')
    opt=p.parse_args()
    out=opt.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    thresholds={'offers':3258852123322,'revised':3258852122977,'rebalance':3258852084906,'paired':3258852020451,
                'products':3258852018161,'shapes':3258852007389,'branches':3258852000221,'prices':3258851982145,'ports':3258851888019,'quartets':3258851873685,
                'inner':3258851396575,'select':3258851323302,
                'tuned':3258851288707,'both':3258850451860}
    prefix=next((name for name in thresholds if getattr(opt,name)),'labels')
    both=prefix!='labels'
    previous=thresholds[prefix]*10**18 if both else None
    plan=ROOT/'matching'/(prefix+'-plan.json')
    totals=ROOT/'matching'/(prefix+'-totals.json')
    runner=ROOT/'audit'/('spread.py' if both else 'expanded.py')
    data=[plan,totals,runner,ROOT/'matching'/'slots.json',
          ROOT/'marks'/'ingredients.json.gz',ROOT/'data'/'exchanges.txt']
    others=None
    if both:
        data.extend([ROOT/'marks'/'comparisons.json',ROOT/'data'/'liu.json'])
        cases=list(json.loads(data[-2].read_bytes()).values())+[json.loads(data[-1].read_bytes())]
        others=[(int(d['M']),d['dimension']) for d in cases]+[(367,5),(134753,10)]
        if len(others)!=21:raise ValueError('comparison data')
    stamp=sha256(''.join(map(digest,data)).encode()).hexdigest()
    listing=out/('rows-'+stamp+'.json')
    receipt=listing.with_suffix('.sha256')
    if not (receipt.exists() and listing.exists() and receipt.read_text().strip()==digest(listing)):
        generated=out/('pending-%d.json'%os.getpid())
        args=['--plan',plan,'--claim',totals] if both and not opt.both else []
        subprocess.run([sys.executable,'-IB',runner,*args,generated],cwd=ROOT,check=True)
        generated.replace(listing)
        receipt.write_text(digest(listing)+'\n')
    source,names=make(*(json.loads(f.read_bytes()) for f in (plan,totals,listing)),others=others,tuned=opt.tuned,previous=previous)
    f=out/'Settlement.lean'
    f.write_text(source)
    print('input',stamp,'proof',digest(f),'declarations',len(names),flush=True)
    if opt.generate_only:return
    env=dict(os.environ,LEAN_PATH=str(out))
    def run(command,log):
        print(command,flush=True)
        for attempt in range(6):
            with (out/log).open('w') as client:
                r=subprocess.run(command,cwd=out,env=env,stdout=client,stderr=subprocess.STDOUT)
            text=(out/log).read_text()
            if not r.returncode or 'interrupted system call' not in text.lower():break
            if attempt<5:
                (out/log).replace(out/(log+f'.interrupted-{attempt+1}'))
                print('retrying after interrupted file read',log,attempt+1,flush=True)
        if r.returncode or re.search(r'(?:^|\s)(?:warning|error):',text,re.M):
            print(text[:1600],flush=True)
            raise ValueError(log)
        return text
    lean=(Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin')
    version=subprocess.check_output([lean/'lean','--version'],text=True).strip()
    r=run([lean/'lean','-j2','-DwarningAsError=true','-o','Settlement.olean',f.name],
          'settlement-build.log')
    hits=re.findall(r"'C7\.Settlement\.([\w]+)' (?:does not depend on any axioms|"
                    r"depends on axioms: \[([^\]]*)\])",r)
    if sorted(a for a,_ in hits)!=sorted(names):raise ValueError('missing axiom lists')
    deps=sorted({v for _,a in hits if a for v in a.split(', ')})
    if set(deps)-{'propext','Quot.sound','Classical.choice'}:raise ValueError(deps)
    rep=run([lean/'leanchecker','-v','Settlement'],'settlement-replay.log')
    if 'replaying Settlement' not in rep:raise ValueError('no replay')
    report=dict(version=version,inputs=stamp,table=digest(listing),proof=digest(f),
                theorems=len(names),axioms=deps,replay=True)
    (out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)


if __name__=='__main__':main()
