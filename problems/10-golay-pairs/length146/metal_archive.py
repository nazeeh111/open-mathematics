"""Reconcile every GPU shard and all replicated CPU shards, then audit sign fibers."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
import math
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
from io import BytesIO

from archive73 import basename
from crt73 import ORBITS
from metal_candidates import store_record, verify_candidate
from review146 import crt_inverse_maps, read_table

HERE=Path(__file__).resolve().parent


def digest(x):
    return sha256(x).hexdigest()


def build_archive(gpu,cpu,destination,spot=None):
    manifest=json.loads((gpu/'manifest.json').read_text())
    entries={'gpu/manifest.json':gpu/'manifest.json','gpu/result.json':gpu/'result.json',
             'cpu/manifest.json':cpu/'manifest.json','crt73.tsv':cpu/'crt73.tsv'}
    for lo in range(manifest['begin'],manifest['end'],manifest['shard']):
        hi=min(manifest['end'],lo+manifest['shard']);name=basename(lo,hi)
        for suffix in ('.json','.log'):entries['gpu/'+name+suffix]=gpu/(name+suffix)
        if (cpu/(name+'.json')).exists():
            for suffix in ('.json','.txt'):entries['cpu/'+name+suffix]=cpu/(name+suffix)
    if spot:
        entries['spot/control-provenance.json']=spot/'control-provenance.json'
        for c in spot.glob('[0-9]*-[0-9]*.json'):
            entries['spot/'+c.name]=c
            entries['spot/'+c.with_suffix('.txt').name]=c.with_suffix('.txt')
    part=destination.with_suffix('.partial')
    with part.open('wb') as base,gzip.GzipFile(fileobj=base,mode='wb',filename='',mtime=0) as zipped:
        with tarfile.open(fileobj=zipped,mode='w|') as tar:
            for name,path in sorted(entries.items()):
                data=path.read_bytes();member=tarfile.TarInfo(name);member.size=len(data)
                tar.addfile(member,BytesIO(data))
    part.replace(destination)


def load_archive(path):
    records={}
    with tarfile.open(path,'r|gz') as tar:
        for member in tar:
            assert member.isfile() and member.name not in records
            records[member.name]=tar.extractfile(member).read()
    return records


def verify(records,binary,partial,cache=None):
    get=lambda k:json.loads(records[k])
    gpu=get('gpu/manifest.json');cpu=get('cpu/manifest.json')
    threshold=gpu['max_dimension']
    assert gpu['begin']==0 and gpu['end']==ORBITS and gpu['shard']==cpu['width'] and cpu['interval']==[0,ORBITS]
    assert 0<=threshold<=10 and gpu['hashes']['crt73.tsv']==cpu['table_sha256']==digest(records['crt73.tsv'])
    assert gpu['hashes']['folded73']==cpu['binary_sha256']
    if binary:assert digest(binary.read_bytes())==cpu['binary_sha256']
    for name,expected in {**cpu['source_sha256'],**gpu['hashes']}.items():
        if name in ('metal146','folded73','crt73.tsv'):continue
        paths=[p/name for p in (HERE,HERE/'metal',HERE.parent) if (p/name).is_file()]
        assert len(paths)==1 and digest(paths[0].read_bytes())==expected,name
    totals=Counter();dims_total=Counter();signs=Counter();all_hits=set();overlap=Counter();spot_overlap=Counter();shards=0
    expected_files={'gpu/manifest.json','cpu/manifest.json','crt73.tsv'}
    with TemporaryDirectory() as t:
        table=Path(t)/'crt73.tsv';table.write_bytes(records['crt73.tsv'])
        rows=read_table(table);maps=crt_inverse_maps(rows)
        for lo in range(0,ORBITS,gpu['shard']):
            hi=min(lo+gpu['shard'],ORBITS);name=basename(lo,hi)
            receipt='gpu/'+name+'.json'
            if partial and receipt not in records:continue
            rawfile='gpu/'+name+'.log';raw=records[rawfile];info=get(receipt)
            expected_files.update((receipt,rawfile))
            lines=raw.decode('ascii').splitlines()
            assert lines[0].split()==['range',str(lo),str(hi)] and digest(raw)==info['log_sha256']
            tag,rej,lifts,seconds=lines[-1].split()
            assert tag=='summary' and min(int(rej),int(lifts))>=0 and math.isfinite(float(seconds)) and float(seconds)>=0
            assert [info[k] for k in ('start','end','rejected','lifts','gpu_seconds')]==[lo,hi,int(rej),int(lifts),float(seconds)]
            dims={};candidates={}
            for row in lines[1:-1]:
                tag,*nums=row.split();numbers=list(map(int,nums))
                if tag=='dimension':
                    d,n=numbers;assert 0<=d<=36 and str(d) not in dims and n>0;dims[str(d)]=n
                else:
                    idx,d,n=numbers;assert tag in ('candidate','fallback') and lo<=idx<hi and idx not in candidates and 0<=d<=36
                    assert (tag=='fallback')==(d>threshold) and (n==2**32-1 if d>threshold else 0<n<=1<<d)
                    candidates[idx]=(d,n)
            assert sum(dims.values())+int(rej)==hi-lo and sum(v*(1<<int(k)) for k,v in dims.items())==int(lifts)
            assert info['dimensions']==dims and info['candidate_orbits']==len(candidates)
            # Every solution of each large-dimensional fiber is deferred, regardless of its hit count.
            for d,n in dims.items():
                if int(d)>threshold:assert sum(v[0]==int(d) for v in candidates.values())==n
            expected=set()
            for idx,(d,count) in candidates.items():
                file=cache/f'{idx:011}.json' if cache else None
                if file and file.is_file() and partial:
                    ref=json.loads(file.read_text());assert (ref['dimension'],ref['reported_count'])==(d,count)
                else:
                    ref=verify_candidate(idx,d,count,rows,maps,binary,table)
                    if file:
                        store_record(file,ref)
                assert ref['orbit']==idx
                if ref['witnesses']:
                    raise RuntimeError(f"verified length-146 witness {ref['witnesses']}")
                for seed,s,t,status,_ in ref['signs']:
                    entry=(seed,int(s,16),int(t,16),status)
                    assert entry not in expected and entry not in all_hits
                    expected.add(entry)
            supplied={(i,int(s,16),int(t,16),status) for i,s,t,status in info['masks']}
            assert expected==supplied and len(supplied)==len(info['masks'])
            all_hits.update(expected);signs.update(z[3] for z in expected)
            dims_total.update(dims);shards+=1
            totals.update(orbits=hi-lo,inconsistent=int(rej),lifted=int(lifts),candidate_orbits=len(candidates),ordered_masks=len(expected))
            for src,replication in (('cpu/',overlap),('spot/',spot_overlap)):
                if src+name+'.json' not in records:continue
                crc=get(src+name+'.json');cr=records[src+name+'.txt']
                expected_files.update((src+name+'.json',src+name+'.txt'))
                assert digest(cr)==crc['sha256'] and crc['interval']==[lo,hi]
                fields={};hist={};chits=set()
                for x in cr.decode().splitlines():
                    q,*n=x.split()
                    if q=='range':assert list(map(int,n))==[lo,hi];fields['range']=hi-lo
                    elif q=='dimension':k,v=n;assert k not in hist;hist[k]=int(v)
                    elif q=='solution':i,s,t=n;chit=(int(i),int(s,16),int(t,16));assert chit not in chits;chits.add(chit)
                    else:assert q not in fields;fields[q]=int(n[0])
                assert crc['counts']==fields and crc['dims']==hist==dims
                assert fields['affine']==sum(dims.values()) and fields['inconsistent']==int(rej) and fields['lifted']==int(lifts)
                assert fields['range']==hi-lo and fields['hits']==fields['expanded']==len(chits)//2
                assert chits=={z[:3] for z in expected} and crc['signs']==dict(Counter(z[3] for z in expected))
                replication.update(shards=1,orbits=hi-lo,lifts=int(lifts),ordered_masks=len(chits))
    table=''.join(f'{i}\t{s:#x}\t{t:#x}\t{status}\n' for i,s,t,status in sorted(all_hits)).encode()
    result=dict(complete_universe=False,shards=shards,counts=dict(totals),sign_counts=dict(signs),
                cpu_overlap=dict(overlap),high_cpu_overlap=dict(spot_overlap),dimensions=dict(dims_total),selectors_sha256=digest(table),
                manifest_sha256=digest(records['gpu/manifest.json']))
    if not partial:
        expected_files.add('gpu/result.json')
        if 'spot/control-provenance.json' in records:
            expected_files.add('spot/control-provenance.json')
            pins=get('spot/control-provenance.json')
            starts=[(i//gpu['shard'])*gpu['shard'] for i in (13193539758,27007980419,ORBITS-1)]
            assert pins['width']==gpu['shard'] and pins['extent']==ORBITS
            assert pins['starts']==starts and pins['base_cpu_manifest_sha256']==digest(records['cpu/manifest.json'])
            assert pins['binary_sha256']==cpu['binary_sha256'] and pins['table_sha256']==cpu['table_sha256']
            assert pins['coordinator_sha256']==digest((HERE/'high_controls.py').read_bytes())
            assert spot_overlap['shards']==3 and all('spot/'+basename(lo,min(lo+gpu['shard'],ORBITS))+'.txt' in records for lo in starts)
        assert expected_files==set(records)
        orig=get('gpu/result.json')
        assert orig['shards']==shards and orig['counts']==dict(totals) and orig['sign_counts']==dict(signs)
        assert orig['complete_universe'] and digest(records['gpu/manifest.json'])==orig['manifest_sha256']
        assert totals['orbits']==ORBITS
        result['complete_universe']=True
    return result,table


def live(gpu,cpu,spot=None):
    records={'gpu/manifest.json':(gpu/'manifest.json').read_bytes(),'cpu/manifest.json':(cpu/'manifest.json').read_bytes(),
             'crt73.tsv':(cpu/'crt73.tsv').read_bytes()}
    for f in gpu.glob('*-*.json'):
        name=f.stem
        sources=[(gpu,'gpu','.log'),(cpu,'cpu','.txt')]
        if spot:sources.append((spot,'spot','.txt'))
        for src,prefix,ext in sources:
            if not (src/(name+'.json')).exists():continue
            for suffix in ('.json',ext):records[prefix+'/'+name+suffix]=(src/(name+suffix)).read_bytes()
    return records


if __name__=='__main__':
    if not __debug__:raise RuntimeError('normal Python mode required')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('path',type=Path,help='archive to verify or GPU directory for --pack / --live')
    cli.add_argument('--cpu-dir',type=Path)
    cli.add_argument('--spot',type=Path)
    cli.add_argument('--cpu-binary',type=Path)
    cli.add_argument('--pack',type=Path)
    cli.add_argument('--live',action='store_true')
    cli.add_argument('--cache',type=Path)
    cli.add_argument('--selectors',type=Path)
    cli.add_argument('--receipt',type=Path)
    a=cli.parse_args()
    if a.pack:build_archive(a.path,a.cpu_dir,a.pack,a.spot)
    records=live(a.path,a.cpu_dir,a.spot) if a.live else load_archive(a.pack or a.path)
    if a.cache:a.cache.mkdir(parents=True,exist_ok=True)
    result,tsv=verify(records,a.cpu_binary.resolve() if a.cpu_binary else None,a.live,a.cache)
    if not a.live:
        result['archive_sha256']=digest((a.pack or a.path).read_bytes())
        result['audit_sources_sha256']={p.name:digest(p.read_bytes()) for p in
            (Path(__file__),HERE/'metal_candidates.py',HERE/'review146.py',HERE.parent/'lean/replay_odd_signs.py')}
    if a.selectors:a.selectors.write_bytes(tsv)
    if a.receipt:a.receipt.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print(json.dumps(result,sort_keys=True))
