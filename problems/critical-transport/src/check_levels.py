"""Replay the strip scores, check displayed probabilities and run independent tiny cases.
Requires the published experiment tables. Full reruns use replay.py --through levels.
"""
from pathlib import Path
import sys,hashlib,subprocess
from fractions import Fraction as F
from itertools import combinations
from arch_check import read
from levels_measure import sweep
from arch_poly import calculate
from harmonic_dual import compute
from neighbors import measure
from levels_lab import document

def equal(script,output,*args):
    b=subprocess.check_output([sys.executable,'-B','src/'+script+'.py',*args])
    assert b==Path('results/'+output+'.csv').read_bytes(),(script,output)

def score():
    a=read('results/level_law.csv');p=read('results/level_forecasts.csv')
    s=read('results/level_scores.csv')
    assert len(a)==len(p)==10419 and len(s)==15
    for n in (32,64,128):
        actual=[r for r in a if int(r['height'])==n]
        forecasts=[r for r in p if int(r['height'])==n]
        pairs=[(int(r['lower']),int(r['upper'])) for r in actual]
        assert pairs==list(combinations(range(1,n),2))
        assert sum(F(r['polymer_lo']) for r in actual)<=1<=sum(F(r['polymer_hi']) for r in actual)
        mass=[(F(r['polymer_lo'])+F(r['polymer_hi']))/2 for r in actual]
        T=sum(mass);mass=[r/T for r in mass]
        for r in [r for r in s if int(r['height'])==n]:
            h=[F(row[r['rule']]) for row in forecasts];T=sum(h)
            tv=sum(max(y/T-x,0) for x,y in zip(mass,h,strict=True))
            assert F(r['TV_lo'])<=tv<=F(r['TV_hi'])
    assert [r['target'] for r in s].count('pass')==1
    assert any(r['rule']=='blend' and r['height']=='128' and r['target']=='pass' for r in s)
    print('10,419 outcomes and all 15 maximizing-event distances reproduced.')

def verify_exact():
    def contains(row,key,q):
        a,b=q
        assert F(row[key+'lo'])<=a<=b<=F(row[key+'hi']),row
    m=read('results/level_masses.csv')
    for j,x,y,d in sweep(10,560):contains(m[j-1],'B_',(x,y))
    a=read('results/arch_series.csv')
    assert len(a)==132 and [int(v["rows"]) for v in a]==list(range(1,133))
    for h in (1,2,4,8,18):contains(a[h-1],'',calculate(h,600))
    q=read('results/neighbors.csv')
    for h in (1,2,5):
        for k,z in zip(('B','A','L','prob','two_over_one'),measure(h,720)):
            contains(q[h-1],k+'_',z)
    b=read('results/harmonics.csv')
    for j in (0,2,3,4):
        for h in (2,4):
            row=next(r for r in b if int(r['rows'])==h and int(r['j'])==j)
            contains(row,'B_',compute(h,j,1120))
    print('Small independent runs of the regular projection, arch polynomial, derivatives and separated functional passed.')

def main():
    if not __debug__:raise RuntimeError('assertions required')
    for name in ('arch','angle_mass','levels','neighbors','harmonics','replicas','root_walk','root_forecasts'):
        for r in Path('results/'+name+'.sha256').read_text().splitlines():
            h,p=r.split(None,1);assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
    subprocess.run([sys.executable,'-B','src/scalar_check.py'],check=True)
    for script,output in [('arch_check','arch_scores'),('angle_score','angle_scores'),
        ('neighbors_score','neighbors_scores'),('short_gap','short_gap'),('levels_score','level_scores'),
        ('cut_heights','cut_heights'),('gap_law','level_gaps'),('harmonic_score','harmonic_scores'),
        ('arch_differences','arch_differences'),('replicas','replicas')]:
        equal(script,output)
    equal('levels_score','level_law','--law')
    equal('replicas','replica_scores','--score')
    equal('root_predict','root_forecasts')
    equal('root_measure','root_measured')
    equal('root_measure','root_scores','--score')
    assert document()==Path('Levels.html').read_text()
    subprocess.run([sys.executable,'-B','src/check_gap_lists.py'],check=True)
    score();verify_exact()
    print('All recorded strip scores, gap probabilities, source checks and the interactive document passed.')
if __name__=='__main__':main()
