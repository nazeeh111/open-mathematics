"""Build a new local replay directory, or resume completed atomic stages.
Run as python src/replay.py DIRECTORY [--through levels|levels-small|strips|core|signs|words|sides|exact|large|precision].
The directory name must be one plain filename. Replays stay under ./replays.
"""
from pathlib import Path
import sys,os,subprocess,shutil,argparse,re,hashlib,json,time
PROJECT=Path(__file__).resolve().parent.parent
PYTHON=str(Path(sys.executable).absolute())
ENV=dict(os.environ,OPENBLAS_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1',PYTHONUNBUFFERED='1')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def files():
    for sub in ('src','lab','notes'):
        for p in sorted((PROJECT/sub).iterdir()):
            if p.is_file() and (p.suffix!='.md' or p.name.endswith('protocol.md')) and p.suffix in {'.py','.cpp','.hpp','.jobs','.mjs','.html','.css','.sh','.js','.md'}:yield p
    yield PROJECT/'Makefile'
def launch(args):
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]{0,62}',args.name):raise ValueError('use a new plain local directory name')
    base=PROJECT/'replays'
    assert not base.is_symlink()
    base.mkdir(exist_ok=True)
    root=base/args.name
    if root.is_symlink():raise ValueError('refusing a link')
    pins={str(p.relative_to(PROJECT)):digest(p) for p in files() if p.suffix!='.md' or p.name.endswith('protocol.md')}
    if not root.exists():
        root.mkdir()
        for sub in ('src','notes','lab','results','log'): (root/sub).mkdir()
        for p in files():shutil.copy2(p,root/p.relative_to(PROJECT))
        (root/'inputs.json').write_text(json.dumps(pins,indent=2))
    else:
        if not args.resume:raise ValueError('directory exists. Choose a new name or use --resume')
        assert not (root/'inputs.json').is_symlink()
        assert json.loads((root/'inputs.json').read_text())==pins,'source version changed. Use a new replay name.'
        for f,h in pins.items():
            p=root/f;assert p.resolve()==p and digest(p)==h,f
        for sub in ('results','log','build'):assert not (root/sub).is_symlink()
    print('Replay directory',root,flush=True)
    subprocess.run(['make',*(['build/arch_paths','build/bridge_strip'] if args.through.startswith('levels') else ['all'])],cwd=root,env=ENV,check=True)
    def stage(name,cmd,into=None,stdin=None,extra=()):
        cmd=[PYTHON,'-B','src/'+cmd[0]+'.py',*cmd[1:]] if not cmd[0].startswith('build/') else cmd
        files=([into] if into else [])+list(extra)
        def target(x):return (root/x) if x=='Lab.html' else root/'results'/x
        stamp=root/'log'/(name+'.json')
        if stamp.exists():
            a=json.loads(stamp.read_text())
            assert set(a['output'])==set(files)
            for f,h in a['output'].items():assert digest(target(f))==h, f
            print('Verified previous stage',name,flush=True);return
        for f in files:
            if target(f).exists():raise RuntimeError(f'Unsealed output in replay {name}, preserve it and choose a fresh name')
        print('Running',name,flush=True)
        tmp=root/'log'/(name+'.part')
        if tmp.exists():
            # Never erase an interrupted computation or silently accept its stdout.
            moved=tmp.with_name(name+'.interrupted.'+str(time.time_ns()))
            tmp.rename(moved)
        start=time.monotonic()
        with open(tmp,'xb') as dest,open(root/'log'/(name+'.log'),'ab') as log:
            req=(root/'notes'/(stdin+'.jobs')).read_bytes() if stdin else None
            subprocess.run(cmd,input=req,stdout=dest,stderr=log,env=ENV,cwd=root,check=True)
        if into:tmp.rename(target(into))
        else:tmp.rename(root/'log'/(name+'.stdout'))
        assert all(target(f).stat().st_size>0 for f in files)
        stamp.write_text(json.dumps(dict(cmd=cmd,stdin=stdin,seconds=time.monotonic()-start,output={f:digest(target(f)) for f in files}),indent=2))
    def csv(name,script=None,*params):stage(name,[script or name,*params],name+'.csv')
    def obj(name,script=None):stage(name,[script or name],name+'.json')
    if args.through in ('levels','levels-small'):
        # Preserve the submitted decimals. The two forecast reconstructions are
        # separate outputs. No bridge measurements are copied into this replay.
        for key in ('arch.sha256','angle_mass.sha256','neighbors.sha256','levels.sha256',
                    'replicas.sha256','harmonics.sha256','root_walk.sha256','root_forecasts.sha256',
                    'level_kernels.csv','level_forecasts.csv'):
            src=PROJECT/'results'/key
            dest=root/'results'/key
            if not dest.exists() and not dest.is_symlink():shutil.copyfile(src,dest)
            assert not dest.is_symlink() and digest(src)==digest(dest)
        stage('identity',['scalar_check'])
        csv('new_kernels','levels_predict')
        csv('new_forecasts','levels_predict','results/new_kernels.csv')
        stage('walk_recurrence',['check_level_input'])
        csv('short_gap')
        csv('root_forecasts','root_predict')
        if args.through=='levels-small':
            csv('regular_sample','levels_measure','16','700')
            csv('dual_sample','harmonic_dual','2','4')
            csv('angles_sample','angle_mass','1','2','4')
            csv('pair_sample','neighbors','1','2','3','4')
            csv('arches_sample','arch_poly','1','2','4','8','16')
            return
        stage('strip_transfer',['build/bridge_strip','1','16'],'strip_raw.csv')
        csv('strip_bounds')
        csv('cut_heights')
        stage('direct_arch',['build/arch_paths','12'],'arch_paths.csv')
        csv('arch_moments','arch_poly')
        csv('arch_scores','arch_check')
        csv('angle_mass');csv('angle_direct');csv('angle_scores','angle_score')
        csv('neighbors');csv('neighbors_direct');csv('neighbors_scores','neighbors_score')
        csv('level_masses','levels_measure','128')
        csv('level_law','levels_score','--law');csv('level_scores','levels_score')
        csv('root_measured','root_measure')
        csv('root_scores','root_measure','--score')
        csv('level_gaps','gap_law');csv('replicas');csv('replica_scores','replicas','--score')
        csv('arch_series');csv('arch_differences')
        csv('harmonics');csv('harmonics_direct','harmonics','--direct')
        csv('harmonic_dual');csv('harmonic_scores','harmonic_score')
        return
    # The new strip work has its own independent sequence.
    if args.through=='strips':
        csv('layer_readings','layer_walk')
        csv('layer_predictions','layer_predict')
        csv('layer_measurements','layer_measure')
        csv('layer_scores','layer_score')
        csv('layer_bounds','layer_certificate')
        stage('layer_validation',['layer_check'])
        csv('layer_scale')
        stage('forty_eight',['forty_eight'])
        csv('strip_forecasts','strip_forecast')
        stage('spin_check',['check_strip'])
        stage('finite_path_check',['strip_check_paths'])
        stage('strip_transfer',['build/bridge_strip','1','16'],'strip_raw.csv')
        csv('strip_bounds')
        csv('strip_scores','strip_score')
        csv('renewal')
        return
    # These stages do not use any archived numerical output.
    obj('sensors')
    csv('sensor_forecasts','sensor_predict')
    csv('aligned_forecasts','aligned_predict')
    csv('sensor_check');csv('aligned_check')
    obj('holes');obj('cubic','cubic_check');obj('local')
    csv('beyond');csv('collisions','collision')
    csv('sphere_forecasts','sphere_predict');csv('sphere','sphere_measure')
    csv('sphere_certificate','sphere_certify');csv('sphere_scores','sphere_score')
    csv('stable');obj('clock_limits');obj('clock_modes')
    csv('outer');obj('sharp')
    obj('flow_laws','flow_discover')
    csv('flow_forecasts','flow_predict')
    csv('flow','flow_measure');csv('flow_scores','flow_score');obj('flow_jump')
    csv('flow_correction');csv('coupled');csv('bridge_slope')
    stage('flow_validation',['check_flow'])
    if args.through=='core':return
    stage('ward_candidates',['build/ward_search','13'],'ward_candidates.csv')
    csv('ward_bounds','ward_exact');obj('ward_four')
    if args.through=='signs':return
    csv('word_forecasts','word_predict')
    stage('word_pin',['replay_pin','words'],'words.sha256')
    csv('words','word_measure')
    csv('word_scores','word_score')
    csv('word_certificate','word_exact')
    csv('word_positive','word_bound')
    if args.through=='words':return
    csv('side_forecasts','side_predict')
    stage('side_pin',['replay_pin','sides'],'sides.sha256')
    csv('sides','side_measure')
    csv('side_scores','side_score')
    csv('side_laws','side_score','laws')
    csv('side_correlations','side_score','conditions')
    obj('side_obstruction','side_proof')
    csv('seam');csv('seam_bounds','seam_check')
    obj('side_paths');obj('side_conditioned')
    csv('side_growth')
    stage('arc_validation',['arc_check'])
    stage('series_validation',['fast_side'])
    stage('side_validation',['check_sides'])
    if args.through=='sides':return
    csv('forecasts','predict')
    csv('polymer','contract','2','8','0','1')
    csv('loops','contract','2','8','.5,1,1.5,2','0')
    csv('cycle_counts','enumerate_check')
    csv('holdout_forecasts','holdout','predict')
    csv('holdout','holdout','measure')
    csv('certificates','certify');csv('wall')
    csv('triangle','build/triangle','17','0','.5','1','1.5','2')
    csv('angles');csv('interior')
    stage('polygon_forecasts',['learn'],'polygon_forecasts.csv',extra=['learned.json'])
    stage('diverse_forecasts',['diverse'],'diverse_forecasts.csv',extra=['diverse.json'])
    csv('polygon','polygon','measure');csv('polygon_score','polygon','evaluate')
    csv('moments');csv('order','order_probe');obj('probe','probe_random')
    csv('spectrum','spectrum','measure','14');csv('gaps','spectrum','compare');csv('discovery','discover')
    csv('nesting_forecasts','nesting_predict');csv('nesting')
    stage('loop-check',['loop_check'],'loop-check.txt')
    stage('fields',['field','2','8'],'fields.jsonl')
    stage('shiftfields',['shiftfields'],'shiftfields.jsonl')
    stage('smalltables',['tables_exact'],extra=[f+'.csv' for f in ('comparison','errors','interaction','wall_summary')])
    if args.through=='exact':return
    csv('extended');csv('odd_forecasts','odd');csv('height_forecasts','height_predict');csv('pressure_forecasts','pressure_predict')
    for out,jobs in [('pilot','pilot'),('extension','extension'),('large','large'),('high','high'),('odd','parity'),('refine','refine')]:
        stage(out,['mps'],out+'.csv',jobs)
    for out,jobs in [('tri_mps_check','t-validate'),('tri_mps','t-main'),('tri_mps_large','t-large')]:
        stage(out,['mps_triangle'],out+'.csv',jobs)
    csv('tri_diagnostics','mps_angles','results/tri_mps_check.csv','results/tri_mps.csv','results/tri_mps_large.csv')
    stage('height',['height'],'height.csv','height')
    stage('pressure',['pressure'],'pressure.jsonl','pressure')
    stage('pressure_score',['pressure_score'],extra=['pressure_values.csv','pressure_doublings.csv'])
    stage('large_tables',['tables_extended'],extra=[f+'.csv' for f in ('mps_summary','tri_summary','nesting_scores','loop_scores','height_scores')])
    csv('rim_forecasts','rim_predict')
    stage('rim_positive',['build/rim'],'rim_positive.csv')
    stage('rim',['rim'],'rim.jsonl','rim')
    csv('rim_scores','rim_score')
    stage('doubling_base',['rim'],'doubling_base.jsonl','doubling-base')
    csv('doubling_forecasts','doubling_predict')
    stage('doubling_test',['doubling_measure'],'doubling_test.jsonl')
    csv('doubling_scores','doubling_score')
    stage('lab',['lab'],extra=['Lab.html'])
    if args.through=='large':return
    stage('tri_mps_hi',['mps_triangle'],'tri_mps_hi.csv','t-hi')
    stage('height_hi',['height'],'height_hi.csv','height-hi')
    stage('doubling_hi',['doubling_measure','--high'],'doubling_hi.jsonl')
    csv('doubling_precision')
    stage('doubling_validation',['check_doubling'])
    stage('precision',['precision'],extra=['tri_precision.csv','height_precision.csv'])
if __name__=='__main__':
    if not __debug__: raise RuntimeError("run without -O")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name')
    parser.add_argument('--through',choices=['levels','levels-small','strips','core','signs','words','sides','exact','large','precision'],default='core')
    parser.add_argument('--resume',action='store_true')
    launch(parser.parse_args())
