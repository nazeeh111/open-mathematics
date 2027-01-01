"""Independent summary checks. Use make dynamics for the full interval calculations."""
import json,csv,subprocess,sys,math
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
def rows(name):return list(csv.DictReader(open('results/'+name+'.csv')))
def main():
    if not __debug__:raise ValueError('run without optimization')
    d=Path('results')
    for script,out in [('flow_discover','flow_laws.json'),('coupled','coupled.csv'),('flow_score','flow_scores.csv')]:
        assert subprocess.check_output([sys.executable,'-B','src/'+script+'.py'],stderr=subprocess.PIPE)==(d/out).read_bytes()
    g=json.loads((d/'flow_laws.json').read_text())['gates']
    for key,deg,c in [('quadratic',2,'-1/5'),('cubic',3,'-1/5'),('three',5,'-8/5'),('six',5,'-8/5'),('jump',3,'21/500')]:
        assert g[key]['degree']==deg and g[key]['coefficient']==c and g[key]['verified_order']==7
    v=json.loads((d/'flow_jump.json').read_text())
    den=v['den'];assert v['direct_checks']==108
    a,b=[Q(y,den) for y in v['t']]
    f=lambda z:Q(121,1000)*z*z*(2*z-1)-Q(1,10)
    assert f(a)<0<f(b) and Q(95,100)<a<b<Q(96,100)
    for field,lo,hi in [('threshold','0.9997559194327','0.9997559194328'),('mean','.1104975016586','.1104975016587')]:
        assert Q(lo)*den<v[field][0]<=v[field][1]<Q(hi)*den
    data=rows('flow_scores')
    pts=(256,4096,65536,1048576)
    assert len(data)==72 and {tuple(int(r[c]) for c in ['N','arity','u4','v']) for r in data}==set(product(pts,[3,6],[-1,0,1],[-1,0,1]))
    for r in data:
        for k in ['scaled','relative','prediction']:
            assert int(r[k+'_lo'])<=int(r[k+'_hi'])
    X=lambda row:max(abs(Q(int(row['relative_'+z]),int(row['den']))) for z in ['lo','hi'])
    for m in [3,6]:
        peak=[max(X(row) for row in data if int(row['arity'])==m and int(row['N'])==N) for N in pts]
        assert peak==sorted(peak,reverse=True) and peak[-1]<Q(45,10000)
        print(m,'children. Worst final relative error at most',format(float(peak[-1]),'.5%'))
    for row in rows('flow_forecasts'):
        if row['u4']=='0' and row['v']=='0':
            n=int(row['den'])
            assert 32*int(row['lower'])**4<5*n**4<32*int(row['upper'])**4
    print('Five nonlinear orders and coefficients, jump bracket and 72 finite intervals checked')
if __name__=='__main__':main()
