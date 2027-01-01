"""Make a deterministic ZIP of the public study and verify the publication list.
Run in a completed research folder. No network access and no Git operations.
"""
from pathlib import Path
from zipfile import ZipInfo,ZipFile,ZIP_DEFLATED
import hashlib,re,sys,csv,json
P=Path(__file__).resolve().parent.parent
NAME='critical-transport'
PDF={'critical-transport','nesting-fields','common-loops','ordered-walks','bridge-slopes',
     'strip-universality','layered-magnets','lattice-bridges','critical-laws','side-length','boundary-order','endpoint-stability','finite-restriction'}
def collect():
    files={Path(k) for k in ['.gitignore','README.md','HANDOFF.md','POSITION.md','FORECAST.md','FOLLOWUP.md','STRIP.md','LAYERS.md','STRIP-LIMITS.md','LEVELS.md','Levels.html','verification.md','Lab.html','Seams.html','requirements.txt','Makefile']}
    for sub,extensions in [('src',{'.cpp','.py','.hpp','.sh'}),('lab',{'.css','.html','.js','.mjs'}),
            ('results',{'.csv','.json','.sha256','.jsonl','.txt'}),('paper',{'.tex'}),('figures',{'.pdf'}),('media',{'.png'})]:
        for f in (P/sub).iterdir():
            if f.name.startswith('.') or f.name=='word_bound.csv':continue
            if f.suffix in extensions:files.add(f.relative_to(P))
    for f in (P/'notes').iterdir():
        if f.name.endswith(('protocol.md','.jobs')) or f.name in {'doubling-precision.md','precision.md','angles-extended.md'}:
            files.add(f.relative_to(P))
    files.update(Path('output/pdf/'+x+'.pdf') for x in PDF)
    return sorted(files,key=lambda f:f.as_posix())
def sha(b):return hashlib.sha256(b).hexdigest()
def validate(files):
    available=set(files)|{Path('SHA256SUMS'),Path(NAME+'.zip')}
    for f in files:
        path=P/f
        assert path.resolve()==path and path.is_file() and path.stat().st_size>0,str(f)
        if f.suffix=='.pdf':
            assert path.read_bytes().startswith(b'%PDF'),f
            continue
        if f.suffix=='.png':
            assert path.read_bytes().startswith(b'\x89PNG'),f
            continue
        data=path.read_text()
        assert '\0' not in data and '\ufffd' not in data
        forbidden=['/Us'+'ers/','/pri'+'vate/tmp/','/ho'+'me/','BEGIN OPEN'+'SSH PRIVATE KEY','gh'+'p_','github_'+'pat_','xox'+'b-','AP'+'I_KEY=','AUTH'+'_TOKEN=']
        for key in forbidden:assert key not in data,(f,key)
        if f.suffix=='.md' and len(f.parts)==1:
            for loc in re.findall(r'\]\(([^)\s]+)\)',data):
                if loc.startswith(('https://','#')):continue
                z=loc.split('#')[0].rstrip('/')
                assert Path(z) in available or any(str(x).startswith(z+'/') for x in available),(f,loc)
        if f.suffix=='.tex':
            for inc in re.findall(r'\\input\{([^}]+)\}',data):
                assert Path('paper/'+inc+'.tex') in available,(f,inc)
            for pic in re.findall(r'\\workpic\{([^}]+)\}',data):
                assert Path('figures/'+pic+'.pdf') in available,(f,pic)
        if f.suffix=='.sha256':
            for line in data.splitlines():
                h,k=line.split(None,1)
                assert Path(k) in available and sha((P/k).read_bytes())==h,(f,k)
        if f.suffix=='.json':json.loads(data)
        if f.suffix=='.jsonl':
            for line in data.splitlines():json.loads(line)
        if f.suffix=='.csv':
            rr=csv.reader(data.splitlines());n=len(next(rr))
            assert all(len(r)==n for r in rr),(f,n)
def manifest(files):
    return ''.join(f'{sha((P/f).read_bytes())}  {f.as_posix()}\n' for f in files)
def main():
    if not __debug__:raise ValueError('Run without optimization')
    files=collect()
    validate(files)
    sums=manifest(files)
    if '--list' in sys.argv:
        print('\n'.join(str(x) for x in files));return
    if '--check' in sys.argv:
        assert (P/'SHA256SUMS').read_text()==sums
    else:
        (P/'SHA256SUMS').write_text(sums)
    files.append(Path('SHA256SUMS'))
    zipfile=P/(NAME+'.zip')
    if '--check' not in sys.argv:
        temp=P/(NAME+'.zip.new')
        assert not temp.exists()
        with ZipFile(temp,'x',compression=ZIP_DEFLATED,compresslevel=9) as z:
            for f in files:
                item=ZipInfo(NAME+'/'+str(f),(2027,1,1,0,0,0))
                item.external_attr=0o100644<<16
                item.create_system=3
                z.writestr(item,(P/f).read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
        temp.replace(zipfile)
    if zipfile.is_file():
        with ZipFile(zipfile) as z:
            assert z.testzip() is None
            assert z.namelist()==[NAME+'/'+str(x) for x in files]
            for x in files:assert z.read(NAME+'/'+str(x))==(P/x).read_bytes(),x
        print('ZIP bytes',zipfile.stat().st_size,'sha256',sha(zipfile.read_bytes()))
    print(len(files),'public files including the manifest. Link targets, package inputs and protocol pins passed.')
if __name__=='__main__':main()
