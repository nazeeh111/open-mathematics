"""Verify the archived case coverage and replay a small collection of actual calculations.
Run from the project root with the science Python environment. All test output goes to stdout.
"""
from __future__ import annotations
import itertools,math,hashlib,json,sys,csv,subprocess,io
from pathlib import Path
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from math import isclose
R=Path('results')
def read(name):
    with (R/(name+'.csv')).open() as f:
        v=list(csv.DictReader(f))
    assert v and all(None not in r and None not in r.values() for r in v),name
    return v
def verify_hashes():
    n=0
    for path in sorted(R.glob('*.sha256')):
        for row in path.read_text().splitlines():
            sig,p=row.split(None,1)
            assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==sig,(p,sig)
            n+=1
    assert n>=92
    print(n,'entries across',len(list(R.glob('*.sha256'))),'protocol and forecast lists verified')
def jobs(name):
    for row in (Path('notes')/(name+'.jobs')).read_text().splitlines():
        if not row.strip() or row.startswith('#'):continue
        yield from itertools.product(*(x.split(',') if x!='*' else 'full L B P S U'.split() for x in row.split()))
def approx(a,b,rel=5.e-10,ab=1.e-13):
    assert isclose(float(a),float(b),rel_tol=rel,abs_tol=ab),(a,b)
def coverage(high):
    for name,n in {'layer_readings':11,'layer_predictions':36,'layer_measurements':36,'layer_bounds':36,'layer_scores':36,'layer_scale':53,
        'strip_raw':16,'strip_bounds':16,'strip_forecasts':48,'strip_scores':48,'renewal':16,'bridge_slope':17,'flow':72,'flow_forecasts':9,'flow_scores':72,'flow_correction':36,'coupled':3,
        'doubling_forecasts':468,'doubling_scores':6,'doubling_precision':3,'ward_candidates':11,'ward_bounds':11,'word_forecasts':3072,'word_positive':256,'word_certificate':2304,
        'side_correlations':6912,'side_forecasts':6912,'side_laws':108,'side_scores':27,'sides':6912,
        'seam':17476,'seam_bounds':152,'side_growth':32,'word_scores':48,'words':3072,'rim_positive':160,'rim_forecasts':950,'rim_scores':50,'outer':45,'forecasts':42,'polymer':42,'loops':168,'holdout':112,'holdout_forecasts':49,'certificates':98,'cycle_counts':561,
        'comparison':77,'errors':64,'angles':297,'triangle':5845,'polygon':3253,'diverse_forecasts':3253,'polygon_forecasts':3253,
        'polygon_score':120,'spectrum':220,'gaps':135,'discovery':30,'nesting':120,'nesting_forecasts':120,'height_scores':25,
        'sphere':276,'sphere_forecasts':276,'sphere_scores':276,'sphere_certificate':276,'pressure_values':64,'pressure_doublings':40,
        'interaction':7,'wall':455,'wall_summary':15,'loop_scores':140,'sensor_forecasts':18,'sensor_check':18,'aligned_check':6,
        'tri_summary':35,'mps_summary':106,'moments':172,'interior':63,'collisions':70,'beyond':63,'stable':9}.items():
        v=read(name)
        assert len(v)==n,(name,len(v),n)
        for row in v:
            for x in row.values():assert x.lower() not in {'nan','inf','-inf'},(name,row)
    for name,j in [('pilot','pilot'),('extension','extension'),('large','large'),('high','high'),('refine','refine'),('odd','parity')]:
        A=Counter((int(a),b,float(c),int(d),int(e)) for a,b,c,d,e in jobs(j))
        B=Counter((int(r['k']),r['case'],float(r['n']),int(r['source']),int(r['chi'])) for r in read(name))
        assert A==B,(name,A-B,B-A)
    for name,j in [('tri_mps_check','t-validate'),('tri_mps','t-main'),('tri_mps_large','t-large')]+([('tri_mps_hi','t-hi')] if high else []):
        A={(int(a),float(b),int(c)) for a,b,c in jobs(j)}
        allrows=read(name)
        B={(int(r['m']),float(r['n']),int(r['cap']),r['type'],int(r['t'])) for r in allrows}
        assert B=={(*k,t,i) for k in A for t in ('base','left','vacuum') for i in (range(k[0]) if t!='vacuum' else [-1])}
        assert len(B)==len(allrows)
    for name,j in [('height','height')]+([('height_hi','height-hi')] if high else []):
        assert Counter((int(a),int(b)) for a,b in jobs(j))==Counter((int(r['k']),int(r['cap'])) for r in read(name))
    raw=[json.loads(x) for x in (R/'pressure.jsonl').read_text().splitlines()]
    assert Counter((int(a),float(b),int(c)) for a,b,c in jobs('pressure'))==Counter((r['k'],r['n'],r['cap']) for r in raw)
    raw=[json.loads(x) for x in (R/'rim.jsonl').read_text().splitlines()]
    keys=Counter((int(a),float(b),int(c)) for a,b,c in jobs('rim'))
    assert keys==Counter((r['k'],r['n'],r['cap']) for r in raw)
    assert keys==Counter((int(r['k']),float(r['n']),int(r['cap'])) for r in read('rim_scores'))
    assert all(len(r['values'])==2*r['k']-2 and all(math.isfinite(x) for v in r['values'] for x in v) for r in raw)
    for r,f in zip(read('rim_scores'),csv.DictReader(io.StringIO(py('rim_score'))),strict=True):
        for col in r:
            if r[col]=='':assert f[col]==''
            else:approx(f[col],r[col])
    for task,file in [('base','base'),('test','test'),('hi','hi')]:
        data=[json.loads(x) for x in (R/('doubling_'+file+'.jsonl')).read_text().splitlines()]
        plan=Counter((int(a),float(b),int(d)) for a,b,d in jobs('doubling-'+task))
        assert plan==Counter((r['k'],r['n'],r['cap']) for r in data)
        assert all(len(r['values'])==2*r['k']-2 and all(math.isfinite(t) for pair in r['values'] for t in pair) for r in data)
    print('All scheduled keys and table counts verified'+(' including precision extensions' if high else ' for the original caps'))
def archived():
    from check_flow import main as check_dynamics
    from check_doubling import main as check_exponents
    check_dynamics();check_exponents()
    from check_words import main as check_patterns
    check_patterns()
    from check_sides import main as check_side_events
    check_side_events()
    prev=500000
    for i,r in enumerate(read('ward_bounds'),3):
        assert int(r['n'])==i and int(r['denominator'])==10**6 and int(r['from_numerator'])==prev
        assert int(r['max_coefficient_upper_times_1e22'])<0 and prev<int(r['to_numerator'])
        prev=int(r['to_numerator'])
    assert prev==621973
    assert json.loads((R/'ward_four.json').read_text())['identity'] is True
    C=read('comparison')
    assert {(int(r['k']),r['case']) for r in C}==set(itertools.product(range(2,9),'L B P S U wall twowalls slit taper steps crook'.split()))
    for r in C:
        z,w,m=map(float,(r['R0'],r['Rw'],r['R1']))
        assert 0<min(z,w,m) and max(z,w,m)<1
        for k,x in [('power0',z**8),('powerw',w**5),('power1',m**10),('walk_pred',w**.625),('spin_pred',m**1.25),('mixed_pred',m**.75*w**.25),
                    ('D_w',math.log(z**8/w**5)),('D_i',math.log(z**8/m**10))]:approx(x,r[k])
    for r in read('certificates'):
        assert int(r['radius'])*10**27<int(r['green_numerator'])
    sums=Counter()
    for r in read('cycle_counts'):
        if r['case']=='full':sums['subsets']+=int(r['multiplicity'])
        if r['case']=='full' and r['loops']=='0' and r['sector']=='1':sums['chords']+=int(r['multiplicity'])
    assert sums=={'subsets':524288,'chords':62656},sums
    for r in read('spectrum'):
        assert 1<=float(r['high'])/float(r['low'])<=1.00000000011
    for r in read('wall_summary'):
        k=int(r['k']);approx(r['even'],r['odd'],rel=1.e-8)
        if k==128:assert abs(float(r['odd'])-(3-math.sqrt(3))/6)<.00075
    for r in read('sphere_certificate'):
        den=int(r['den']);assert den==10**32
        for v in ['z','forecast','leading']:
            a,b=(int(r[v+'_'+side]) for side in ['lower','upper']);assert 0<a<b and b-a<=2*den//10**9
        assert int(r['z_lower'])>int(r['forecast_upper']) and int(r['forecast_lower'])>int(r['leading_upper'])
    for r in read('collisions'):assert float(r['absolute_difference'])<1e-12
    v=json.load(open('results/clock_modes.json'))
    c=lambda k,i:Decimal(v[k]['limit'][i])
    assert c('even',1)<c('odd',0)
    assert c('binary_quarter',1)<c('binary_0',0)
    a=read('stable')[-1]
    assert Decimal(a['limit_lower'])<c('continuous',0)<c('continuous',1)<Decimal(a['limit_upper'])
    for r in read('nesting'):
        p=[float(r[f'p{i}']) for i in range(9)]
        assert all(x>=0 for x in p)
        approx(sum(p),1)
        approx(sum(i*v for i,v in enumerate(p)),r['mean'])
    assert sum(int(r['verified_values']) for r in read('sensor_check'))==51
    for t in ('uniform','mixed','critical'):
        v=[r for r in read('outer') if r['assignment']==t]
        assert [sum(int(r[k]) for r in v) for k in ['graphs','triples','quadruples','deletions']]==[240,293664,293512,1174048]
        assert all(float(r[k])<=1+1.e-11 for r in v for k in ['max_triangle_ratio','max_crossing_ratio','max_hit_ratio'])
    for r in json.load(open('results/sharp.json'))['tests'].values():
        assert Decimal(r['direct'][0]['ratio'])<1<Decimal(r['direct'][1]['ratio'])
        assert Decimal(r['root'][0])<Decimal(r['root'][1])<=Decimal(r['root'][0])+Decimal('1e-20')
    print('Stored equations, powers, controls, integer intervals and independent count totals verified')
def run(cmd,stdin=''):
    res=subprocess.run(cmd,input=stdin,text=True,capture_output=True)
    if res.returncode:raise RuntimeError(str(cmd)+'\n'+res.stderr[-2600:])
    return res.stdout
def py(name,*argv,stdin=''):return run([sys.executable,'-B','src/'+name+'.py',*argv],stdin)
def quick():
    for script,out in [('word_predict','word_forecasts'),('word_measure','words')]:
        sample=list(csv.DictReader(io.StringIO(py(script,'2'))))
        for row,ref in zip(sample,(r for r in read(out) if r['k']=='2'),strict=True):
            for col in ref:approx(row[col],ref[col])
    alt=list(csv.DictReader(io.StringIO(py('word_bound','2'))))
    assert len(alt)==256 and all(int(t['joint_lo'])>0 for t in alt)
    assert py('ward_exact','6').splitlines()==(R/'ward_bounds.csv').read_text().splitlines()[:5]
    pos=list(csv.DictReader(io.StringIO(run(['build/rim','4']))))
    for a,b in zip(pos,(z for z in read('rim_positive') if int(z['k'])<=4),strict=True):
        for col in b:approx(a[col],b[col])
    from rim import profile
    for n in (0.,.5,1.,1.5,2.):
        actual=profile(4,n,96)['values']
        expected=[float(r['common_over_n']) for r in pos if int(r['k'])==4 and float(r['n'])==n]
        assert len(expected)==6
        assert max(abs(complex(*z)-y) for z,y in zip(actual,expected,strict=True))<2e-10
    print('Fresh eight-probe, positive deletion, boundary charge and finite sign checks passed')
    assert json.loads(py('sharp'))==json.load(open('results/sharp.json'))
    assert py('flow_measure')==(R/'flow.csv').read_text()
    assert json.loads(py('flow_jump'))==json.loads((R/'flow_jump.json').read_text())
    assert py('flow_predict')==(R/'flow_forecasts.csv').read_text()
    for name in ['bridge_slope','side_growth','flow_correction']:
        A=list(csv.DictReader(io.StringIO(py(name))))
        for a,b in zip(A,read(name),strict=True):
            for key in a:
                if a[key]!=b[key]:approx(a[key],b[key],rel=2e-7,ab=2e-10)
    print('Fresh scaling, finite-tree, inverse-transform and angular tests passed')
    print(py('arc_check').strip())
    print(py('fast_side').strip())
    assert py('side_measure','2').splitlines()==['k,shift,pair,mask,hit0,hit1,hit2,hit3']
    from geometry import graph,contract_input
    from tables import read as tab
    from predict import spin,spin_resolvent,green
    from pressure import contract
    from pressure_score import measure
    from lab import recursive,honey
    for name,store in [('sensors','sensors'),('sensor_predict','sensor_forecasts'),('aligned_predict','aligned_forecasts'),
                       ('holes','holes'),('aligned_check','aligned_check'),('sensor_check','sensor_check')]:
        ext='json' if name in {'holes','sensors'} else 'csv'
        assert py(name)==(R/(store+'.'+ext)).read_text(),name
    print('Replayed 69 rational checks on expanded graphs through 2,187 sites and the pinned-hole counterexample')
    for k in [2,3]:
        for v in [r for r in tab('forecasts') if int(r['k'])==k]:
            c=v['case'];approx(green(k,c),v['green']);approx(spin(k,c),v['spin']);approx(spin_resolvent(k,c),v['spin'])
    for file,ns,mode in [('polymer','0','1'),('loops','.5,1,1.5,2','0')]:
        Z=list(csv.DictReader(io.StringIO(py('contract','2','3',ns,mode))))
        expected=[r for r in read(file) if int(r['k'])<=3]
        for r,v in zip(Z,expected,strict=True):
            assert r['case']==v['case']
            for col in ('k','n','states','chord','vacuum','ratio','F'):approx(r[col],v[col])
    print('Sparse magnet, parity magnet, walk and direct open and closed transfers verified')
    raw=run(['build/triangle','5','0','.5','1','1.5','2'])
    v=list(csv.DictReader(io.StringIO(raw)))
    for r,s in zip(v,[t for t in read('triangle') if int(t['m'])<=5],strict=True):
        for col in s:approx(r[col],s[col])
    for name in ('interior','moments','local','cubic_check'):
        out=py(name)
        if name=='cubic_check':
            for row,ref in zip(json.loads(out),json.load(open('results/cubic.json')),strict=True):
                assert row.pop('wave_error')<1.e-12;ref.pop('wave_error');assert row==ref
        if name=='local':assert json.loads(out)[1]['full']['paths']==80
    approx(float(py('wall','4').splitlines()[1].split(',')[2]),next(r['green_before'] for r in read('wall') if r['k']=='4'))
    tri=py('mps_triangle',stdin='5 0,1 64\n')
    assert len(tri.splitlines())==23
    for n in (.5,1.,1.5,2.):
        r=measure(contract(3,n,32))
        v=next(k for k in read('nesting') if k['case']=='full' and k['k']=='3' and float(k['n'])==n)
        approx(r['variance'],v['mean'])
    spec=run(['build/strip'],'6 1 0 0 1e-10 300\n').split()
    assert 0<float(spec[6])<=float(spec[7]) and float(spec[7])/float(spec[6])<1+1.1e-10
    print('Triangular and pole identities, defect switches, cubic correction, wall, strip, charge sectors verified')
    item=next(r for r in read('sphere_scores') if r['d']=='3' and r['L']=='8' and r['rule']=='B' and r['a']=='0' and r['b']=='1')
    out=run(['build/spherical'],f'3 8 B 1\n{item["W"]} 0 1\n')
    approx(next(csv.DictReader(io.StringIO(out)))['z'],item['z'])
    f=py('field','2','2');assert len(f.splitlines())==12
    x=recursive();g=honey()
    assert len(x)==5 and len(g)==7
    print('Rebuilt the web laboratory path data and checked the finite magnetic solver')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without Python optimization')
    verify_hashes();coverage('--high' in sys.argv);archived()
    run([sys.executable,'-B','src/layer_check.py'])
    run([sys.executable,'-B','src/forty_eight.py'])
    for name in ('strip_bounds','strip_score','renewal'):
        key=name if name!='strip_score' else 'strip_scores'
        assert py(name)==(R/(key+'.csv')).read_text(),name
    print('Layered spin intervals, the 48-seam example and all 16 bridge heights checked')
    if '--quick' in sys.argv:quick()
    print('Audit passed')
