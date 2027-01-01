"""Compile a self-contained lab with the three frozen pair trials and gap laws."""
from pathlib import Path
import csv,json
from levels_score import pins

def rows(name):
    with open('results/'+name+'.csv') as f:return list(csv.DictReader(f))
def document():
    pins()
    by={str(n):[] for n in [32,64,128]}
    for a,b in zip(rows('level_forecasts'),rows('level_law'),strict=True):
        assert all(a[k]==b[k] for k in ('height','lower','upper'))
        by[a['height']].append([float(a[k]) for k in ('blend','walk','magnet','total','power')]+[float(b['polymer_lo'])])
    for n,q in by.items():assert len(q)==(int(n)-1)*(int(n)-2)//2
    gaps=rows('level_gaps')
    masses=rows('level_masses')
    stats=[[1.,0.,0.]]
    for j,(a,b) in enumerate(zip(gaps,masses,strict=True),1):
        assert int(a['rows'])==j==int(b['height'])
        stats.append([float(b['B_lo']),float(a['I_lo']),float(a['two_lo'])])
    paths=json.loads(Path('Lab.html').read_text().split('application/json">')[1].split('</script>')[0])['grid']['8']['full']['paths']
    assert all(len(p)==len(set(p)) and p[0]==15 and p[-1]==976 for p in paths)
    longest={}
    for v in rows('root_measured'):
        a=longest.setdefault(v['rows']+'-'+v['copies'],[])
        assert int(v['maximum'])==len(a)
        a.append(1-float(v['cdf_lo']))
    assert len(longest)==8 and sum(map(len,longest.values()))==488
    data=json.dumps({'longest':longest,'trials':by,'stats':stats,'paths':paths},separators=(',',':'))
    assert '<' not in data and 'NaN' not in data
    html=Path('lab/levels.html').read_text()
    for tag,s in [('CSS',Path('lab/levels.css').read_text()),('SCRIPT',Path('lab/levels.js').read_text()),('DATA',data)]:
        assert html.count('/* '+tag+' */')==1
        html=html.replace('/* '+tag+' */',s)
    return html
if __name__=='__main__':
    target=Path('Levels.html')
    target.write_text(document())
    print(target.name,target.stat().st_size,'bytes')
