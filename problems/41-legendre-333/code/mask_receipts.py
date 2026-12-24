"""Reconstruct the two historical streams per group and their exact solver sources."""
import json
from pathlib import Path
import argparse
import mask_lifts as m

SUPPLEMENT = '78113bb296019681ad38097c5c8d4980d88abe989edbabf28fde13109a005ae5'


def runs(g):
    if g<4:
        return ('d12' if g<3 else 'd18','dcheck21')
    return ('ht21','hta21') if g==4 else ('gx24','gxa24')


def unpack(record,name,source,g,table):
    order = record['order']
    header = record['header']
    step = table[0][1]
    assert header[0][0]==m.digest(source) and len(header[0][1])==64
    assert header[1:]==[g,table[-1][1],step]
    assert sorted(order)==list(range(len(table)))
    data = [json.dumps(header)]
    extra = record['extra']
    assert len(extra)==9
    for u in extra:
        assert type(u) is int or (type(u) is list and len(u)==len(table))
    for i,k in enumerate(order):
        a,b,*v = table[k]
        more = [u if type(u) is int else u[i] for u in extra]
        full = v[:3]+more[:5]+v[3:5]+more[5:8]+v[5:]+more[8:]
        assert full[-1]==0 and m.common(g,full)==v
        line = 'interval '+' '.join(map(str,[g,a,b,*full]))
        data.append(json.dumps([m.digest(line.encode()),line],separators=(',',':')))
    stream = ('\n'.join(data)+'\n').encode()
    assert m.digest(stream)==record['sha256'],(name,g)
    return stream


def files():
    if not __debug__:
        raise SystemExit('Enable assertions.')
    raw = m.RECORDS.with_name('mask-runs.json').read_bytes()
    assert m.digest(raw)==SUPPLEMENT
    spec = json.loads(raw)
    sources = spec['sources']
    streams = spec['streams']
    assert set(sources)=={p for g in range(8) for p in runs(g)}
    assert set(streams)=={f'{p}-g{g}' for g in range(8) for p in runs(g)}
    for p,lines in sources.items():
        yield p+'.cpp',''.join(lines).encode()
    for g,items in m.checks().items():
        table = [[a,b,*v] for (a,b),v in items.items()]
        for p in runs(g):
            key = f'{p}-g{g}'
            src = ''.join(sources[p]).encode()
            yield key+'.jsonl',unpack(streams[key],p,src,g,table)


def verify(folder=None):
    if folder is not None:
        folder.mkdir(parents=True,exist_ok=False)
    total = 0
    for name,data in files():
        if folder is not None:
            with (folder/name).open('xb') as f:
                f.write(data)
        if name.endswith('.jsonl'):
            total += data.count(b'\n')-1
    assert total==17100
    print('Historical mask runs: 7 solver sources, 16 streams, 17,100 reports verified')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extract',type=Path,help='write files to a new directory')
    verify(parser.parse_args().extract)
