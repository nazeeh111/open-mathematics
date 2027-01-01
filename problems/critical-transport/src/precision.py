"""Follow-up high-cap estimates. Write these to separate files, preserving original scores."""
import csv,sys
from pathlib import Path
from mps_angles import main as mps_diagnostics
from contextlib import redirect_stdout
from tables import read,table,save
from angles import kernel,h
from mps_angles import groups
def checks():
    with open('results/tri_precision.csv','w') as f:
        with redirect_stdout(f):mps_diagnostics(['results/tri_mps_hi.csv'])
    diag=read('tri_precision')
    orig=table('tri_summary',lambda r:(int(r['m']),float(r['n']),int(r['cap'])))
    g=groups('results/tri_mps_hi.csv')
    assert set(g)=={(97,0.,256),(129,0.,256)}
    for r in diag:
        m=int(r['m']);v=g[m,0.,256];j=round(m/4-.5);c=m//2
        assert all(x.real>0 or k==('base',c) for k,x in v.items())
        r.update(quarter=(j+.5)/m,observed=v['left',j].real/v['left',c].real)
        K=kernel(m,0)[1,c,:]
        r['theory']=(K[j]/K[c])**h(0.)
        r['rel']=r['observed']/r['theory']-1
        ref=orig[m,0.,192]
        print(m,'triangle changes at cap 256')
        for j in ['linear','pole','shape_rms','shape_max','flux','phase_rel','observed']:
            print(j,ref[j],r[j])
    save('tri_precision',diag)
    hi=read('height_hi')
    assert {(int(r['k']),int(r['cap'])) for r in hi}=={(48,192),(64,192),(64,256)}
    base=table('height_forecasts',lambda r:int(r['k']))
    for r in hi:
        k=int(r['k'])
        for j in ('0','1'):
            r['excess'+j]=float(r['fourth'+j])/float(r['var'+j])**2-3
            for metric in ('var','fourth'):
                key=metric+j
                r[key+'_rel']=float(r[key])/float(base[k][key])-1
        print(k,r['cap'],r['var0'],r['var1'],r['fourth0_rel'],r['fourth1_rel'],r['excess0'],r['excess1'])
    save('height_precision',hi)
if __name__=='__main__':checks()
