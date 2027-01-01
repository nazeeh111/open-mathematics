"""Assemble a standalone offline model explorer from the certified input tables."""
from pathlib import Path
from fractions import Fraction as F
import csv,json
def items(name):
    with open('results/'+name+'.csv') as f:return list(csv.DictReader(f))
def compile_html():
    # The exact difference against finite decimal endpoints always terminates.
    rows={};test=items('layer_predictions')
    for p,b in zip(test,items('layer_bounds'),strict=True):
        assert all(p[k]==b[k] for k in ('case','rows','offset'))
        r={**p,**b}
        for key in ('spin','connected'):
            d=max(abs(F(p[key])-F(b[key+'_lo'])),abs(F(p[key])-F(b[key+'_hi'])))
            n=d*10**26
            assert n.denominator==1 and 0<d<F(1,10**10)
            digits=str(n.numerator)
            r[key+'_bound']=digits[0]+'.'+digits[1:].rstrip('0')+' × 10^−'+str(27-len(digits))
        rows.setdefault(p['case'],[]).append(r)
    assert len(rows)==4 and all(len(r)==9 for r in rows.values())
    inputs=[list(x.values()) for x in items('layer_readings')]
    assert len(inputs)==11
    data=json.dumps(dict(profiles=rows,readings=inputs),separators=(',',':'))
    assert '<' not in data
    p=Path('lab')
    html=(p/'seams.html').read_text().replace('/* CSS */',(p/'seams.css').read_text()).replace('/* SCRIPT */',(p/'seams.js').read_text()).replace('/* DATA */',data)
    assert '/* CSS */' not in html and '/* DATA */' not in html
    return html
if __name__=='__main__':
    p=Path('Seams.html')
    p.write_text(compile_html())
    print('Seams.html',p.stat().st_size,'bytes')
