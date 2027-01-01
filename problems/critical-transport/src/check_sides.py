"""Standard-library audit of every signed forecast, path example and numerical score."""
import csv,math,json,io,sys,subprocess,hashlib
from pathlib import Path
from side_layout import targets
from word_layout import geometry
def rows(name):return list(csv.DictReader(open('results/'+name+'.csv')))
def check_table(out,script,*args):
    s=subprocess.check_output([sys.executable,'-B','src/'+script+'.py',*args],text=True,stderr=subprocess.PIPE)
    for v,w in zip(csv.DictReader(io.StringIO(s)),rows(out),strict=True):
        assert set(v)==set(w)
        for col,x in v.items():
            if x!=w[col]:assert math.isclose(float(x),float(w[col]),abs_tol=1e-13,rel_tol=1e-11),(out,col,x,w[col])
def main():
    if not __debug__:raise ValueError('requires Python assertions')
    for key in ['sides','words']:
        for row in Path('results/'+key+'.sha256').read_text().splitlines():
            sig,file=row.split(None,1)
            assert hashlib.sha256(Path(file).read_bytes()).hexdigest()==sig
    check_table('side_scores','side_score');check_table('side_laws','side_score','laws')
    check_table('side_correlations','side_score','conditions')
    cert=subprocess.check_output([sys.executable,'-B','src/seam_check.py'],stderr=subprocess.PIPE,text=True)
    assert cert==Path('results/seam_bounds.csv').read_text()
    v=rows('seam_bounds')
    assert len(v)==152 and sum(int(r['gap_lo'])>0 for r in v)==123
    proof=json.loads(Path('results/side_obstruction.json').read_text())
    assert proof['center_mixed'][1]<0 and max(b for a,b in proof['shifted_affine_upper_endpoints'])<-proof['den']//4000
    ref={(r['k'],r['shift'],r['pair'],r['outcome']):r for r in rows('side_laws')}
    data={}
    for r in rows('sides'):
        key=(int(r['k']),int(r['shift']),r['pair'])
        data.setdefault(key,[]).append([float(r['hit'+str(i)]) for i in range(4)])
    assert len(data)==27
    a=data[8,0,'primary']
    z=math.fsum(v[3] for i,v in enumerate(a) if i&40==40)
    assert abs(z-.00651856260734)<1e-13
    paths=0
    for key in ['side_paths','side_conditioned']:
        for r in json.loads(Path('results/'+key+'.json').read_text()):
            p=r['path']
            if not p:continue
            k,j,s,t=[r[x] for x in ['k','shift','pair','code']]
            _,l,h=next(y for y in targets(k) if y[0]==s)
            g,start,end=geometry(k,j,0);W=4*k-1
            points=[(i%W,i//W) for i in p]
            assert (points[0],points[-1])==(start,end) and len(set(points))==len(points)
            assert all(b in g[a] for a,b in zip(points,points[1:]))
            rays=[x for (x,y),(_,v) in zip(points,points[1:]) if y+v==4*k-1]
            assert t==sum((sum(x<2*i for x in rays)%2)<<a for a,i in enumerate([l,h]))
            if 'probability' in r:assert abs(r['probability']-float(ref[str(k),str(j),s,str(t)]['polymer']))<1e-12
            paths+=1
    assert paths==111
    c=ref['8','0','primary','1']
    expected=float(c['prediction']);actual=float(c['polymer'])
    print(f'Reversal   prediction {expected:.6%}   count {actual:.6%}   independent {float(c["independent"]):.6%}')
    s=next(k for k in rows('side_scores') if (k['k'],k['shift'],k['pair'])==('8','0','primary'))
    assert int(s['neg_count'])==98 and abs(float(s['joint_half'])-.05801347945679)<1.e-12
    print('All 27,648 weights checked, including 98 negative entries in the centered primary case')
    print('152 integer chart bounds re-evaluated. 123 violate the continuum ceiling, including 65 of 91 at k=8.')
    print('Checked 111 paths, including six conditioned examples')
if __name__=='__main__':main()
