"""Replay certificates from a clean problem checkout. Use --help for suites."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT=Path(__file__).resolve().parent
CERT=ROOT/'certificates'


def check(condition,message):
    if not condition:
        raise ValueError(message)


def files(pattern,base=CERT):
    paths=sorted(base.glob(pattern))
    check(bool(paths),pattern)
    return [str(p.relative_to(ROOT)) for p in paths]


def run(*args,cwd=ROOT):
    print('+',*args,flush=True)
    subprocess.run(args,cwd=cwd,check=True)


def py(*args):
    run(sys.executable,'-B','-O',*args)


def tests():
    for group in ('design','decoder','exchange','radius','crowding','volumes','gain','lines','orbits','symmetry','unsigned','completion','spread','tilt','dispersion','pairs','opposite','quantized','integral'):
        py('-m','unittest','discover','-s',group)


def comparisons():
    """Additional cross-record checks. Run after validating the individual inputs."""
    def read(key):
        return json.loads((CERT/key).read_text())
    for m in (4,5,6,8,10):
        c=read(f'cyclic/cyclic-{m}.json')
        check(c['m']==m,'cyclic dimension')
        name=f'm{m}-refined' if m in (5,8) else f'm{m}'
        for group in ('frames','tight'):
            x=read(f'{group}/{name}.json')
            check(len(x['rows'])==2*m-1 and x['lo']*c['den']>c['hi']*x['den'],
                  f'comparison failed in {group}/{m}')
            print('verified comparison',m,group,x['lo'],'/',x['den'],'>',c['hi'],'/',c['den'])


def criteria():
    py('criteria/check.py')
    left,right=[ROOT/'criteria'/('row-k-'+name+'.json') for name in ('direction','gain')]
    frame,gain=(json.loads(p.read_text()) for p in (left,right))
    check(frame['rows']==gain['rows'],'rounding directions')
    check(gain['hi']*10**12 <=10759949797415*gain['den'],'rounded amplification')
    check(frame['lo']*10**12 >=184407191653*frame['den'],'rounded score')
    py('design/certify.py',str(left))
    py('design/independent.py',str(left))
    py('decoder/check_amplify.py','--direct',str(right))


def lines():
    py('lines/verify_defects.py','--table',*files('lines/examples/*.json',ROOT))


def completion_large():
    out=subprocess.check_output([sys.executable,'-B','-O','completion/large.py'],cwd=ROOT)
    check(out.splitlines()==(ROOT/'completion/large.csv').read_bytes().splitlines(),
          'six-dimensional completion records')
    print(out.decode().rstrip())


def completion():
    cert=files('certificates/*.json.gz', ROOT/'completion')
    py('completion/verify.py',*cert)
    py('completion/audit.py',*cert)
    py('completion/optimal.py')
    py('completion/finite.py')
    py('completion/tilt.py')
    py('completion/cap.py')
    py('completion/check_aim.py','completion/aimed.json')
    py('completion/printed.py')
    out=subprocess.check_output([sys.executable,'-B','-O','completion/examples.py'],cwd=ROOT)
    check(out.splitlines()==(ROOT/'completion/examples.csv').read_bytes().splitlines(),
          'completion records')
    py('completion/noise_audit.py')


def unsigned():
    for name in ('four_bound','chart','endpoint','sensitivity','risk_bounds','harmonic','examples'):
        py('unsigned/'+name+'.py')
    py('unsigned/examples.py','--benchmark')
    for folder in ('flags','lifts'):
        paths=files('unsigned/'+folder+'/*.json',ROOT)
        py('unsigned/blocks.py',*paths)
        py('unsigned/audit.py',*paths)
    for key in ('block4','block5','block6','flag5','flag6','flag7'):
        py('unsigned/audit.py','unsigned/lifts/'+key+'.json','--table','unsigned/tables/'+key+'.json')


def symmetry():
    for name in ('proof','second','arrays','risk'):
        py('symmetry/'+name+'.py')


def orbits():
    unit=files('orbits/unit/*.json',ROOT)
    scale=files('orbits/scale/*.json',ROOT)
    constrained=files('orbits/floor/*.json',ROOT)
    py('orbits/verify.py',*unit)
    py('orbits/rigidity.py',*unit)
    py('orbits/audit.py',*unit)
    py('orbits/scale_cert.py','--sources','orbits/unit',*scale)
    py('orbits/scale_audit.py',*scale)
    py('orbits/floor_cert.py',*constrained)
    py('orbits/floor_audit.py','--sources','orbits/unit','--ratio','9/10',*constrained)
    py('orbits/absolute.py')
    py('orbits/paley_opt.py','5','13','17')


WEIGHT_INPUTS=('random-3','random-4','free-4','fourier-4','random-5','free-5','fourier-5',
               'free-6','random-6','random-7','free-7','fourier-7','paley-7')


def weights():
    records=[Path('gain/weights')/(name+'.json') for name in WEIGHT_INPUTS]
    extra='gain/weights/m8-refined.json'
    check(set(files('gain/weights/*.json',ROOT))=={extra,*map(str,records)},'weight inputs')
    py('gain/check_equalize.py','--sources','orbits/unit','--digits','12',*map(str,records))
    py('gain/check_equalize.py','--sources','certificates/frames','--digits','12',extra)
    py('gain/audit_scores.py')
    for key in ('random-3','random-4','free-4'):
        py('gain/sum_decode.py','--integer-design','gain/weights/'+key+'.json')


def weight_comparisons():
    data=subprocess.check_output(
        [sys.executable,'-B','-O','gain/compare_weights.py','--compare-to','orbits/scale',
         *(name+'.json' for name in WEIGHT_INPUTS)],cwd=ROOT)
    check(data.splitlines()==(ROOT/'gain/weights.csv').read_bytes().splitlines(),
          'sum and Euclidean scores')
    print('39 normalized score records reproduced')
    py('gain/audit_noise.py')


def gain():
    frames=[f'certificates/frames/{stem}.json' for stem in ('m4','m5-refined','m6')]
    py('gain/check_powers.py')
    py('gain/check_tables.py')
    py('gain/check_moments.py',*frames)
    py('gain/check_extrapolation.py',*frames)
    py('gain/check_frames.py',*frames)
    results=subprocess.check_output(
        [sys.executable,'-B','-O','gain/check_tail.py',*frames],cwd=ROOT)
    check(results.splitlines()==(ROOT/'gain/tail.jsonl').read_bytes().splitlines(),
          'tail certificates')
    py('gain/audit_tail.py','--unique','gain/tail.jsonl',*frames)


def restrictions():
    for stem in ('m5-refined','m6','m7'):
        start=CERT/'frames'/(stem+'.json')
        record=ROOT/'volumes'/'examples'/(stem+'.json')
        check(record.is_file(),'missing restriction certificate')
        py('volumes/restrict.py',str(start),'--save',str(record))
        py('volumes/verify.py',str(record))


def projections():
    base=ROOT/'crowding'
    for stem in ('m4','m6','m8-refined'):
        start=CERT/'frames'/(stem+'.json')
        result=base/'examples'/(stem+'.json')
        check(result.is_file(),'missing geometric record')
        py('crowding/profile_frames.py',str(start),'--save',str(result))
        py('crowding/verify_profile.py',str(result))
        distances=base/'deletions'/(stem+'.json')
        check(distances.is_file(),'missing distance record')
        py('crowding/distances.py',str(start),'--save',str(distances))
        py('crowding/verify_distances.py',str(distances))


def channel():
    py('exchange/weights.py','19','10','--digits','16')
    for name in ('criterion','compare','five','midpoint','verify_refined'):
        py('radius/'+name+'.py')


def quick():
    py('completion/verify.py','completion/certificates/random4.json.gz')
    py('completion/optimal.py')
    py('unsigned/chart.py')
    py('unsigned/blocks.py','unsigned/flags/n4.json','unsigned/lifts/block4.json')
    py('unsigned/audit.py','unsigned/lifts/block4.json','--table','unsigned/tables/block4.json')
    py('symmetry/proof.py','symmetry/orders/order-21.json')
    py('symmetry/second.py','symmetry/orders/order-21.json')
    py('symmetry/arrays.py','--dimensions','11')
    py('lines/verify_defects.py','lines/examples/q125.json')
    py('orbits/verify.py','orbits/unit/random-3.json')
    py('orbits/scale_cert.py','--sources','orbits/unit','orbits/scale/random-3.json')
    py('orbits/floor_cert.py','orbits/floor/random-3.json')
    py('gain/check_powers.py')
    py('gain/check_tables.py')
    py('gain/check_tail.py','certificates/frames/m4.json')
    py('gain/check_equalize.py','--sources','orbits/unit','--digits','12','gain/weights/free-4.json')
    py('crowding/verify_profile.py','crowding/examples/m4.json')
    py('crowding/verify_distances.py','crowding/deletions/m4.json')
    py('volumes/verify.py','volumes/examples/m5-refined.json')
    py('exchange/weights.py','7','4')
    py('radius/check_channel.py','radius/refined/m5.json')
    py('design/two_extra.py','5','--digits','17')
    a='certificates/frames/m4.json'
    py('design/certify.py',a)
    py('design/independent.py',a)
    py('design/check_balance.py','certificates/tight/m4.json')
    py('design/check_cyclic.py','certificates/cyclic/cyclic-4.json')
    py('design/check_paley.py','certificates/paley/p5.json')
    py('decoder/compare.py','certificates/recovery/pair-4.json')
    py('decoder/check_amplify.py','--direct','certificates/amplification/m4.json')
    py('elliptic/finite.py','certificates/elliptic/grid-4.json')
    py('elliptic/check_tight.py','certificates/elliptic/tight-3.json')


def rates():
    py('elliptic/rate.py')
    py('elliptic/split.py')


def full(fast):
    py('four/verify.py')
    criteria()
    rates()
    py('elliptic/finite.py',*files('elliptic/grid-*.json'))
    py('elliptic/check_tight.py',*files('elliptic/tight-*.json'))
    if fast:
        py('design/accelerate.py',*files('frames/*.json'),*files('tight/*.json'))
    else:
        py('design/certify.py',*files('frames/*.json'))
        py('design/check_balance.py',*files('tight/*.json'))
    py('design/check_cyclic.py',*files('cyclic/*.json'))
    comparisons()
    py('design/check_paley.py',*files('paley/p*.json'))
    py('decoder/compare.py',*files('recovery/pair-*.json'))


def amplification():
    for name in files('amplification/*.json'):
        path=ROOT/name
        record=json.loads(path.read_text())
        original=json.loads((CERT/'frames'/path.name).read_text())
        check(record['rows']==original['rows'],'directions do not match')
    py('decoder/check_amplify.py',*files('amplification/*.json'))


def opposite():
    py('opposite/bench.py','--check')
    py('opposite/audit.py')
    py('opposite/family.py')
    py('opposite/check_paper.py')


def quantized():
    py('quantized/bench.py','--check')
    py('quantized/audit.py')
    py('figures/rounding.py')
    py('quantized/compare.py')
    py('quantized/check_paper.py')


def integral():
    py('integral/bounds.py','--check')
    py('integral/examples.py','--check')
    py('integral/directions.py')
    py('integral/check_paper.py')


def pairs():
    out=subprocess.check_output([sys.executable,'-B','-O','pairs/measure.py'],cwd=ROOT)
    check(out.splitlines()==(ROOT/'pairs/results.csv').read_bytes().splitlines(),
          'two-block and exchange bounds')
    print(out.decode().rstrip(),flush=True)
    py('pairs/dualcheck.py')
    py('pairs/check_tables.py')
    py('pairs/slots.py','1021','401')
    py('pairs/signals.py','dispersion/large/mod-24.json','pairs/records/mod-24-23-volume.json')


def dispersion():
    out=subprocess.check_output([sys.executable,'-B','-O','dispersion/measure.py'],cwd=ROOT)
    check(out.splitlines()==(ROOT/'dispersion/bounds.csv').read_bytes().splitlines(),
          'simultaneous bounds')
    print(out.decode().rstrip(),flush=True)
    py('dispersion/audit.py')
    py('dispersion/large.py')
    py('dispersion/audit_large.py')
    py('dispersion/check_tables.py')


def tilt():
    out=subprocess.check_output([sys.executable,'-B','-O','tilt/compare.py'],cwd=ROOT)
    check(out.splitlines()==(ROOT/'tilt/comparison.csv').read_bytes().splitlines(),
          'volume and score intervals')
    print(out.decode().rstrip(),flush=True)
    py('tilt/audit.py')
    py('tilt/performance.py')
    py('tilt/family.py','3','1000000000000','0','--check')
    py('tilt/check_tables.py')


def spread():
    for module, target in [('bench.py','witnesses.csv'), ('population.py','population.csv')]:
        args=['--compare'] if module=='bench.py' else []
        out=subprocess.check_output([sys.executable,'-B','-O','spread/'+module,*args],cwd=ROOT)
        check(out.splitlines()==(ROOT/'spread'/target).read_bytes().splitlines(),
              'finite comparisons '+target)
        print(out.decode().rstrip(),flush=True)
    py('spread/audit.py')
    py('spread/check_tables.py')
    py('spread/list_examples.py')


def lean():
    base=ROOT/'lean'
    rec=json.loads((base/'replay.json').read_text())
    manifest=json.loads((base/'lake-manifest.json').read_text())
    check({p['name']:p['rev'] for p in manifest['packages']}==rec['packages'],'manifest')
    check(set(rec['sha256'])=={p.name for p in base.glob('*.lean')} |
          {'lean-toolchain','lakefile.toml','lake-manifest.json'},'input set')
    for name,h in rec['sha256'].items():
        check(hashlib.sha256((base/name).read_bytes()).hexdigest()==h,f'digest {name}')
    targets=tomllib.loads((base/'lakefile.toml').read_text())['lean_lib'][0]['roots']
    check(targets==rec['targets'] and set(targets)=={p.stem for p in base.glob('*.lean')},'targets')
    print(len(targets),'modules, build inputs and manifest match the reference')
    run('lake','build',cwd=base)
    reports=rec['reports'].copy()
    extra='../symmetry/HarmonicCertificates.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '0d7c8d626ce8a8382803f83a3ed0acae1e186d74e20a853c3f928af62a85fb6c','additional Lean source')
    for key in ('Stable.synthesis','paired_gram','Stable.mode_upper','Stable.translated_ratio'):
        reports['CriticalFrames.Geometry.'+key]=extra
    extra='../unsigned/Unsigned.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          'c43629bd0edb3a398ce5f1e0f649015f2060e4fea1da83977fbd9a1e500f6bfd','unsigned Lean source')
    axiom_free='CriticalFrames.Unsigned.rectangle_gluing'
    for key in ('no_reciprocal_sum','force_sum','five_label','rectangle_gluing'):
        reports['CriticalFrames.Unsigned.'+key]=extra
    extra='../gain/Angular.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '3d06d959a52990691d612066eb956d5693bccc867064a8cfba32c9ea8a84a67c','angular moments Lean source')
    for key in ('square_mean','cube_mean','weighted_transfer','symmetric_term',
                'next_moment','move_upper','move_lower','crossing'):
        reports['CriticalFrames.Angular.'+key]=extra
    extra='../gain/Weights.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '6f7e76c31b5b4d9c1b7d9c8e2784b04618b73645a55b6be2f8db363930737246','weight certificates Lean source')
    for key in ('total_pos','compare_total','upper','no_better','optimal',
                'oscillation','swap_sign','chord','height_cost','margin'):
        reports['CriticalFrames.Weights.'+key]=extra
    extra='../gain/MixedWidths.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '8166a47ae9b21002695643aeeb2ac787f67639b90e955ac98dae08647f1821df','mixed widths Lean source')
    for key in ('four_means','exchange_product','four_means_euclidean','exchange_euclidean',
                'angular_mass','narrow_error','count_dichotomy','resolvent_test'):
        reports['CriticalFrames.MixedWidths.'+key]=extra
    extra='../completion/OneRow.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          'f07aa2b3f2f248c24488c3348b92333ecbabb8a27e081854c4b01167dc30bcd6','one-row Lean source')
    for key in ('oriented','leaf','transverse','branch','root'):
        reports['CriticalFrames.Geometry.OneRow.'+key]=extra
    extra='../completion/Gap.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '424a2b12c9d34d3ab1a5e732ccb3c64c7b6655f39241fb162b6aae1c0600e7d1','gap Lean source')
    for key in ('upper','transverse','gram','quadratic','lower','product','budget','equivalence'):
        reports['CriticalFrames.Geometry.Completion.'+key]=extra
    extra='../spread/Search.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '57580f88fa257c257ff6ce759ecb8cfbb04d2a30cbb158a98f2423d1949fa0d8','core and volume search Lean source')
    for key in ('step_moments','recenter','off_diagonal','excess_mass',
                'choose_child','ramp','layer_bounds','round_up',
                'round_down','plane_response','probe_quotient',
                'core_moment','sign_replacement','sign_variance','exact_pair'):
        reports['CriticalFrames.Search.'+key]=extra
    extra='../tilt/Volume.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '49be7f3e5e3f184811dba53ae5f5834272f9f333f88b56d12d163ad5a3250282','volume scaling Lean source')
    run('lake','build','Mathlib.Analysis.SpecialFunctions.Log.Basic',cwd=base)
    for key in ('affine_mean','tangent_log','mean_log','affinity',
                'weight_ratio','square_loss','layers','log_budget',
                'entropy_budget','cap_upper','noise_comparison','layer_exponent'):
        reports['CriticalFrames.Volume.'+key]=extra
    extra='../dispersion/Dispersion.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          'd93504a0f99c528e2aec1631344577331fdc531112b4ceac4966bdbdf7304627','small minors Lean source')
    for key in ('field_drift','drift_sum','projection_drift','supporting',
                'row_maximum','path_mass','neighbors','path_variance',
                'slope','compression','regret_step','regret_total'):
        reports['CriticalFrames.Dispersion.'+key]=extra
    extra='../pairs/Pairs.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '5c989b40a3802f63b24713a8cb2614d84252973742d45527665830a6ea89aa9f','two-block Lean source')
    for key in ('log_mean','joint_mean','common_branch','half_sum','balanced_pair',
                'conditional_pair','common_mask','cycles','same_sign','bad_triples',
                'capacity_step','opposite','exchange_score','at_least_one',
                'count_window','slot_sum'):
        reports['CriticalFrames.Pairs.'+key]=extra
    run('lake','build','Mathlib.LinearAlgebra.Matrix.Determinant.Basic',
        'Mathlib.Algebra.Order.Floor.Ring','Mathlib.Data.Real.Archimedean',cwd=base)
    extra='../opposite/Opposite.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '44e13905cd5ee7238ce6a1cbaa02038c1e7aecbc96fb9158c276b2bc851444a1','opposite Lean source')
    for key in ('invariant','two_steps','rectangle','minor_lower',
                'cut_det','isolate','harmonic_step','prefix_log',
                'mean_step','prefix_mean','harmonic_drop','ratio_drop',
                'two_ends','cycle'):
        reports['CriticalFrames.Opposite.'+key]=extra
    extra='../quantized/Rounding.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '11e06569aa6ef3c3d8d9a7123f84bd6701c7b6642f9a6c17f72394ab91ef2bfd','quantized Lean source')
    for key in ('witness','box_iff','cell_iff','cell_gap',
                'integer_center','boundary','diameter','single_lower',
                'code_zero','code_one','same_center','half_obstruction',
                'loss_of_precision','sensor_seventeen'):
        reports['CriticalFrames.Rounding.'+key]=extra
    extra='../quantized/Jung.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '1403f5d2a2f3df8ba59b0e51eb7c06fa27e6e03bc825c527ce74e96848dc581a','Geometry.Jung Lean source')
    for key in ('energy','pair_identity','variance_upper','barycenter',
                'heavy','mean_bound','mass','contact',
                'oriented','finite','radius','spread',
                'sharp','scaled_radius','planar_example'):
        reports['CriticalFrames.Geometry.Jung.'+key]=extra
    extra='../integral/MinorHeight.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '4d49f224d3dbce85a199301db8ac3ff95153e856f7fceabda1265a9f5779395b','Geometry.MinorHeight Lean source')
    for key in ('gap_cost','radial_sum','first_two','zero_labels',
                'double_distance','separated','gauge','volume_step',
                'support_cost'):
        reports['CriticalFrames.Geometry.MinorHeight.'+key]=extra
    extra='../opposite/Middle.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          '2828f904560716ef9823fe61854a363f1e0a6eb3125392f54325f5b52e0d2a72','Middle Lean source')
    for key in ('four','common','via_anchor','fixed','converse'):
        reports['CriticalFrames.Middle.'+key]=extra
    extra='../integral/Agree.lean'
    check(hashlib.sha256((base/extra).read_bytes()).hexdigest()==
          'f67f4b6a57e52fe3888aa72e96f43c07fff83c140f64c4aee7fc8860f1222fab','Agreement Lean source')
    for key in ('square','increasing','outside','clamp_step',
                'bin','mass','row','weighted',
                'pairs','simplify_score','agreement','inside_ball'):
        reports['CriticalFrames.Agreement.'+key]=extra
    for source in sorted(set(reports.values())):
        p=subprocess.run(['lake','env','lean',source],cwd=base,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,text=True)
        print(p.stdout,end='',flush=True)
        p.check_returncode()
        check('sorryAx' not in p.stdout,'admission')
        for name in (k for k,v in reports.items() if v==source):
            pattern=re.escape("'"+name+"' depends on axioms: ["+', '.join(rec['axioms'])+']')
            if name==axiom_free:
                pattern=re.escape("'"+name+"' does not depend on any axioms")
            check(re.search(pattern,p.stdout),'axiom report '+name)
    print(len(reports),'theorem reports match')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('suite',nargs='?',default='quick',
                   choices=['quick','tests','rates','full','paley','independent','amplification','lean','criteria','channel','projections','restrictions','gain','weights','weight-comparisons','lines','orbits','symmetry','unsigned','completion','completion-large','spread','tilt','tilt-noise','dispersion','pairs','opposite','quantized','quantized-noise','integral'])
    p.add_argument('--fast',action='store_true',help='full only, C++17 integer Schur acceleration')
    a=p.parse_args()
    if a.fast and a.suite!='full':
        p.error('--fast applies only to full')
    if a.suite=='full':
        full(a.fast)
    elif a.suite=='paley':
        py('design/replay_paley.py','29','37','--keep','128')
    elif a.suite=='independent':
        py('design/independent.py',*files('frames/*.json'),*files('elliptic/grid-*.json'))
    else:
        {'quick':quick,'rates':rates,'tests':tests,'amplification':amplification,'lean':lean,'criteria':criteria,'channel':channel,'projections':projections,'restrictions':restrictions,'gain':gain,'weights':weights,'weight-comparisons':weight_comparisons,'lines':lines,'orbits':orbits,'symmetry':symmetry,'unsigned':unsigned,'completion':completion,'completion-large':completion_large,'spread':spread,'tilt':tilt,'dispersion':dispersion,'pairs':pairs,'opposite':opposite,'quantized':quantized,'quantized-noise':lambda:py('quantized/trial_check.py'),'integral':integral,'tilt-noise':lambda:py('tilt/noise_check.py')}[a.suite]()
    print('Passed',a.suite,flush=True)
