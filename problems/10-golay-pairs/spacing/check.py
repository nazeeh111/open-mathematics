"""Verify the spacing records, or build and reproduce the finite searches."""
from argparse import ArgumentParser
from array import array
from collections import Counter
from contextlib import ExitStack
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import os
import sys

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / 'audit'
DATA = ROOT / 'records'
CASES = [(10, 3, 1), (170, 6, 3), (170, 7, 3)] + [
    (170, h, 4) for h in range(7, 17)]


def tag(n, h, size):
    return 'length10' if n == 10 else f'h{h}-{size}'


def read(path):
    return path.read_text(encoding='ascii').splitlines()


def sha(path):
    with path.open('rb') as f:
        d = sha256()
        for chunk in iter(lambda: f.read(1 << 20), b''):
            d.update(chunk)
        return d.hexdigest()


def launch(cwd, *cmd, output=None, inp=None, diag=None):
    with ExitStack() as handles:
        def stream(p, mode):
            return handles.enter_context((cwd / p).open(mode)) if p else None
        run(list(map(str, cmd)), cwd=cwd, check=True, stdin=stream(inp, 'rb'),
            stdout=stream(output, 'wb'), stderr=stream(diag, 'wb'))


def python(cwd, script, *args, **kw):
    launch(cwd, sys.executable, '-B', script, *args, **kw)


def compile_cpp(folder, src, *extra):
    exe = folder / src.stem
    launch(folder, os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
           '-Wall', '-Wextra', *extra, src, '-o', exe)
    return exe


def unpack(base, name):
    path = base / name
    path.mkdir()
    with ZipFile(DATA / (name+'.zip')) as inputs:
        for item in inputs.namelist():
            assert item == Path(item).name and item not in ('', '.', '..')
            with (path / item).open('xb') as out:
                out.write(inputs.read(item))
    return path


def equal(old, new, mode='exact'):
    a, b = read(old), read(new)
    if mode == 'basis':
        b = b[:1]
    if mode == 'orbit':
        b = [v.split(' CPU=')[0] for v in b]
    if mode == 'paths':
        b = [v for v in b if not v.startswith(('processed ', 'cpu '))]
    if mode == 'tower':
        b = [v for v in b if v.startswith('tower ')]
    if mode == 'words':
        b = [v.rsplit(' ', 1)[0] if v[0].isdigit() else v
             for v in b if not v.startswith('span ')]
    if mode == 'set':
        a.sort()
        b.sort()
    if a != b:
        raise ValueError(f'{new} differs from {old}')


def controls(root):
    tested = []
    for line in read(root / 'controls.log'):
        if not line.startswith(' signed'):
            continue
        vals = dict(w.split('=') for w in line.split() if '=' in w)
        n = int(vals['n'])
        a, b = vals['X'], vals['Y']
        assert len(a) == len(b) == n and set(a+b) <= {'+', '-'}
        for k in range(1, n):
            assert sum(1 if v[i] == v[i+k] else -1
                       for v in (a, b) for i in range(n-k)) == 0
        tested.append(n)
    assert tested == [2, 10, 26]


def binary(root, replay):
    controls(root)
    python(root, AUDIT/'powers.py', root, output='audit.txt')
    equal(root/'totals.txt', root/'audit.txt')
    print((root/'audit.txt').read_text().rstrip(), flush=True)
    if replay:
        p = root/'run'
        p.mkdir()
        powers = compile_cpp(p, ROOT/'powers.cpp')
        orbit = compile_cpp(p, AUDIT/'orbit.cpp')
        wide = compile_cpp(p, AUDIT/'wide.cpp')
        for exe, name in [(orbit, 'controls.log'), (wide, 'wide.log')]:
            launch(p, exe, output=name)
            equal(root/name, p/name)
        for n, h, size in (CASES if replay=='full' else CASES[:2]):
            k = tag(n, h, size)
            launch(p, powers, n, h, size, output=k+'.native', diag=k+'.diag')
            launch(p, orbit, n, h, size, 'cases', output=k+'.log')
            for ext, mode in [('native', 'exact'), ('diag', 'basis'), ('log', 'orbit')]:
                equal(root/f'{k}.{ext}', p/f'{k}.{ext}', mode)


def graph(root, six, replay):
    flags = ['--six'] if six else []
    python(root, AUDIT/'compare.py', 'pairs', *flags,
           inp='seeds.txt', output='signed-check.txt')
    python(root, AUDIT/'compare.py', 'graph', *flags,
           inp='quotients.txt', output='graph-check.txt')
    for name, expected in [('signed', 'pair-match.log'), ('graph', 'graph-match.log')]:
        equal(root/expected, root/(name+'-check.txt'))
    assert read(root/'paths.log').count(
        f'genuine controls {9 if six else 8} literal comparisons 2008 closed 24') == 1
    assert sum(v.startswith('genuine ') and not v.startswith('genuine controls')
               for v in read(root/'paths.log')) == 5
    print(read(root/'signed-check.txt')[-1], read(root/'graph-check.txt')[-2],
          flush=True)
    if not replay:
        return
    p = root/'run'
    p.mkdir()
    defines = ['-DSIX'] if six else []
    paths = compile_cpp(p, AUDIT/'paths.cc', *defines)
    if replay == 'small':
        launch(p, paths, '--test', output='controls.log')
        ctr = read(p/'controls.log')
        assert ctr and ctr == read(root/'paths.log')[:len(ctr)]
        if not six:
            seeds = compile_cpp(p, ROOT/'seeds.cpp')
            launch(p, seeds, 7, 12, output='small.txt', diag='seeds-diag')
            short = read(p/'small.txt')
            assert short[-1].startswith('group 12 ') and short == read(root/'seeds.txt')[:len(short)]
        return
    first, last, span = (6, 6, 27) if six else (7, 20, 23)
    seeds = compile_cpp(p, ROOT/'seeds.cpp')
    quot = compile_cpp(p, ROOT/'quotients.cpp')
    words = compile_cpp(p, AUDIT/'words.cc', *defines)
    prior = compile_cpp(p, AUDIT/'priorhits.cc', *defines)
    launch(p, seeds, 7, span, output='seeds.txt', diag='seeds-diag')
    launch(p, quot, first, last, span, inp='seeds.txt',
           output='quotients.txt', diag='quot-diag')
    launch(p, words, output='words.log')
    launch(p, paths, inp='directions.txt', output='paths.log')
    launch(p, prior, output='prior.log')
    python(p, AUDIT/'low.py', *flags, '--cross', output='low.log')
    for name in ['pairs.txt', 'directions.txt', 'catalog.txt', 'witness.txt',
                 'prior.log', 'seeds.txt', 'quotients.txt']:
        equal(root/name, p/name)
    equal(root/'paths.log', p/'paths.log', 'paths')
    equal(root/'words.log', p/'words.log', 'words')


def validate_tower(root, powers):
    cases = {}
    for name in [powers/'h6-3.native', root/'projections.txt']:
        for line in read(name):
            kind, h, T, d, *extra = line.split()
            k = int(T), int(d)
            assert h == '6' and k not in cases
            if kind == 'gap':
                assert not extra
                cases[k] = None
                continue
            count = int(extra[0])
            n = k[0].bit_count()
            assert kind == ('write' if n == 4 else 'end')
            before = None
            ranks = []
            for v in extra[1:]:
                inc, nodes, consistent, children = map(int, v.split(','))
                assert nodes == (before if before is not None else 1 << inc)
                assert 0 <= consistent <= min(nodes, children)
                assert children <= consistent << inc
                before = children
                ranks.append((inc, children))
            assert len(ranks) == (4 if n == 4 else 6)
            assert 0 <= count <= before
            if n == 3:
                assert count == 0
            cases[k] = (count, ranks)
    expected = {(t, d) for t in range(1, 64, 2) for d in (1, 2, 4, 5)
                if t.bit_count() in (3, 4) and t != 21 and (t | (t >> 3)) & 7 == 7}
    assert cases.keys() == expected and len(cases) == 44
    assert sum(v is None for v in cases.values()) == 4
    assert sum(v[0] for v in cases.values() if v) == 5726208
    other = {}
    for row in read(root/'tower.txt'):
        kind, t, d, *rest = row.split()
        k = int(t), int(d)
        assert kind=='tower' and k not in other
        if rest == ['gap']:
            other[k] = None
        else:
            assert rest[-2]=='retained'
            other[k] = int(rest[-1]), [tuple(map(int, v.split('/'))) for v in rest[:-2]]
    assert cases == other
    return {k: v[0] for k, v in cases.items() if v and k[0].bit_count() == 4}


def unpack_word(text, T, d, h):
    starts = [i for i in range(h) if (T>>i)&1]
    assert len(starts)==4 and len(text)==64
    rows = [[0]*(8*h) for _ in (0,1)]
    for i,c in enumerate(text):
        k,r = divmod(i,16)
        j,l = divmod(r,8)
        z = ord(c)-ord('I')
        assert -9 <= z <= 9
        rows[j][starts[k]+h*l] = z
    return rows


def packed(row):
    # Base 65536 after adding nine. Every coefficient of the sum
    # of two products is at most 96*18^2=31104.
    bits = array('H', (a+9 for a in row))
    if sys.byteorder!='little':
        bits.byteswap()
    return int.from_bytes(bits.tobytes(),'little')


def cyclic(rows):
    # Recheck all cyclic correlations as integers. The two halves
    # of the ordinary convolution supply the two parts of each lag.
    length = len(rows[0])
    n = sum(packed(row)*packed(row[::-1]) for row in rows)
    w = array('H')
    w.frombytes(n.to_bytes(4*length,'little'))
    if sys.byteorder!='little':
        w.byteswap()
    adjust = 2*length*81 + 18*sum(map(sum,rows))
    assert w[length-1]==85+adjust and not w[-1]
    assert all(w[i-1]+w[i+length-1]==adjust for i in range(1,length))


def capacity(T, d, txt, h):
    # Group by actual mirror pairs before testing all class subsets.
    def orbit(i):
        return min(i%(8*h),(169-i)%(8*h))
    left = [0]*(8*h)
    bits = [0]*(8*h)
    for j in range(85):
        left[orbit(j)] += 1
    demands = []
    for k,j in enumerate(r for r in range(h) if T>>r&1):
        count = 0
        for i in range(16):
            g = orbit(j+h*(i%8)+d*(i//8))
            val = abs(ord(txt[16*k+i])-ord('I'))
            count += val
            left[g] -= val
            bits[g] |= 1<<k
        demands.append(20+5*(count%2)-count)
    assert min(demands)>=0 and sum(left)==sum(demands)
    assert all(a>=0 and a%2==0 for a in left)
    room = [0]*16
    for a,b in zip(left,bits):
        room[b] += a
    for m in range(1,16):
        need = sum(a for j,a in enumerate(demands) if m>>j&1)
        if need>sum(a for i,a in enumerate(room) if i&m):
            return False
    return True


def signed_sets(root, counts, h=6):
    matched = set()
    for line in read(root/'matched.txt'):
        t,d,key = map(int,line.split())
        assert (t,d) in counts and (t,d,key) not in matched
        assert 0<=key<2**64 and key.bit_count()%4==1
        assert sum(((key>>(16*j))&65535).bit_count()%2 for j in range(4))==1
        matched.add((t,d,key))
    before, after = set(), set()
    for line in read(root/'integral.txt'):
        T,d,key,txt = line.split()
        k = int(T),int(d),int(key)
        assert k in matched and line not in before
        assert sum(((ord(c)-ord('I'))%2)<<i for i,c in enumerate(txt))==k[2]
        cyclic(unpack_word(txt,*k[:2],h))
        before.add(line)
        if capacity(*k[:2],txt,h):
            after.add(line)
    rows = read(root/'selected.txt')
    assert after==set(rows) and len(after)==len(rows)
    def keys(z):
        return {tuple(map(int, line.split()[:3])) for line in z}
    expected = (13072,61326,9867,18740,4106) if h==6 else (2482,6100,1273,3380,713)
    assert (len(matched),len(before),len(keys(before)),len(after),len(keys(after))) == expected
    def tab(s):
        return Counter(x[:2] for x in s)
    tabs = [tab(matched),tab(keys(before)),tab(keys(after)),
            Counter(tuple(map(int,l.split()[:2])) for l in before)]
    seen = set()
    total = m = old = num = 0
    for row in read(root/'counts.txt'):
        z = row.split()
        assert z[0]=='case'
        k = tuple(map(int,z[1:3]))
        assert k not in seen
        seen.add(k)
        total += counts[k]
        m += tabs[0][k]
        old += tabs[1][k]
        num += tabs[3][k]
        assert (total,m,old,num)==tuple(int(z[z.index(a)+1]) for a in
                                      ('cumulative','matched','keys','out'))
    assert seen==counts.keys()
    rows=read(root/'capacity.txt')
    assert rows[-1]==f'total {len(before)} survivors {len(after)} keys {len(keys(after))}'
    assert [tuple(map(int,x.split())) for x in rows[:-1]]==[
        (*k,tabs[1][k],tabs[2][k]) for k in sorted(tabs[1])]
    print(f'All {len(before):,} integral words satisfy all cyclic lags. Selected set of {len(after):,} exact.',flush=True)
    return after


def exception(line, accepted):
    target, shift, code = line.rsplit(' ',2)
    assert target in accepted
    t,d,_,_ = target.split()
    s,z = int(shift),int(code)
    assert 1<=s<=85 and s%6==int(d) and 0<=z<2*5**27
    support = {i for i in range(6) if int(t)>>i&1}
    assert all(i%6 in support or (169-int(d)-i)%6 in support for i in range(s))
    digits = [1]+[0]*27
    z //= 2
    for i in range(27,0,-1):
        z,digits[i] = divmod(z,5)
    assert not z
    matches = []
    for r in range(1,28):
        for c in (2,-2):
            if all((digits[i]+(c*digits[i-r] if i>=r else 0)
                    -int(i==0)+c*int(i==r))%5==0 for i in range(28)):
                matches.append((r,c))
    assert len(matches)==1
    return matches[0]


def terminal(lines, accepted):
    assert len(lines)==len(set(lines))==82
    todo = Counter(exception(l,accepted) for l in lines)
    assert todo=={(1,2):34,(1,-2):28,(7,2):4,(7,-2):10,(9,2):6}
    return todo


def check_endpoint(root, accepted):
    lines=read(root/'exceptions.txt')
    print('Binomial matches',terminal(lines, accepted),flush=True)
    counts=Counter(int(z.split()[-2])//6 for z in lines)
    sums=read(root/'endpoints.txt')
    assert len(sums)==15
    for u,z in enumerate(sums):
        data=z.split()
        assert data[:2]==[str(u),'finished']
        assert int(data[data.index('agree')+1])==counts[u]
        jobs=0
        for v in accepted:
            t,d=map(int,v.split()[:2])
            s=d+6*u
            if s<=85 and all((t>>i | t>>((169-i-d)%6))&1 for i in range(min(s,6))):
                jobs+=1
        assert int(data[2])==jobs
    target,shift,code=lines[0].rsplit(' ',2)
    for corrupt in [lines[:-1],lines[:1]+lines[:-1],
                    [f'{target} 0 {code}']+lines[1:],
                    [f'{target} {shift} 0']+lines[1:],
                    [f'unknown {shift} {code}']+lines[1:]]:
        try:
            terminal(corrupt,accepted)
        except AssertionError:
            continue
        raise AssertionError('accepted altered record')
    print('All 15 shift batches accounted for. Five corrupted record sets rejected.')


def signed(root, powers, replay):
    counts=validate_tower(root,powers)
    python(root,ROOT/'cover.py',output='cover.out')
    equal(root/'factors.txt',root/'cover.out')
    python(root,AUDIT/'lines.py',output='lines.out')
    equal(root/'lines.txt',root/'lines.out')
    accepted=signed_sets(root,counts)
    check_endpoint(root,accepted)
    if not replay:
        return
    p=root/'run'
    p.mkdir()
    endpoint=compile_cpp(p,AUDIT/'endpoint.cpp')
    launch(root,endpoint,'controls',output='short.out')
    assert read(root/'short.out')[-1]=='all recorded survivors regenerated'
    if replay!='full':
        return
    power=compile_cpp(p,ROOT/'powers.cpp')
    signs=compile_cpp(p,ROOT/'signs.cpp')
    cap=compile_cpp(p,ROOT/'capacity.cpp')
    match=compile_cpp(p,ROOT/'match.cpp')
    join=compile_cpp(p,AUDIT/'join.cpp','-DALL')
    launch(p,power,170,6,4,'bits',output='projections.txt',diag='diagnostics')
    equal(root/'projections.txt',p/'projections.txt')
    assert (p/'bits').stat().st_size==45809664
    assert sha(p/'bits')==read(root/'bits.sha256')[0]
    launch(p,signs,root/'factors.txt','bits','projections.txt','matched.txt',
           output='integral.txt',diag='counts.txt')
    launch(p,cap,inp='integral.txt',output='selected.txt',diag='capacity.txt')
    for f in ('matched.txt','integral.txt','selected.txt'):
        equal(root/f,p/f,'set')
    for f in ('counts.txt','capacity.txt'):
        equal(root/f,p/f)
    survivors, stats = [], []
    for u in range(15):
        launch(p,match,u,inp='selected.txt',output='current',diag='report')
        survivors.extend(read(p/'current'))
        stats.append(f'{u} '+read(p/'report')[-1].split(' CPU ')[0])
    assert sorted(survivors)==sorted(read(root/'exceptions.txt'))
    # The group counts are independent of iteration order. Calls and
    # cache statistics can depend on tie breaking among class targets.
    def essentials(x):
        v=x.split()
        return v[0],v[2],v[v.index('agree')+1]
    assert list(map(essentials,stats))==list(map(essentials,read(root/'endpoints.txt')))
    launch(root,join,output='join.out')
    equal(root/'tower.txt',root/'join.out','tower')
    assert read(root/'join.out')[-1].startswith('PASS cpu ')
    launch(root,endpoint,output='endpoint.out')
    assert read(root/'endpoint.out')[-1].startswith('PASS matched all exception records and binomials')


FIVE = ROOT/'five'


def projections5(root):
    records = {}
    for row in read(root/'projections.txt'):
        mode, h, t, d, n, *levels = row.split()
        key = int(t), int(d)
        assert (mode,h)==('write','5') and key not in records
        assert len(levels)==4
        steps = []
        total = 32
        for item, dim in zip(levels, (5,6,11,22)):
            rank, parents, consistent, children = map(int,item.split(','))
            assert rank==dim and parents==total
            assert 0 < consistent <= min(parents,children)
            assert children <= consistent<<rank
            total = children
            steps.append((rank,total))
        assert int(n)*2==total
        records[key]=(steps,int(n))
    checks = {}
    for row in read(root/'tower.txt'):
        mode, t, d, *levels, last, n = row.split()
        assert mode=='tower' and last=='retained'
        key = int(t), int(d)
        assert key not in checks
        checks[key] = ([tuple(map(int,v.split('/'))) for v in levels], int(n))
    assert records==checks
    assert set(records)=={(t,d) for t in (15,23,27,29) for d in range(1,5)}
    assert sum(n for _,n in records.values())==121634816
    assert read(root/'bits.sha256')==['06a130a16a352d39a66d66c48abefc4251410cc8b6cfbf6a143ba9d39cd3c3a3']
    return {key:n for key,(_,n) in records.items()}


def path5(root, label):
    from math import gcd
    dirs = read(root/('directions.txt' if label=='seed' else 'anchor-directions.txt'))
    assert dirs==sorted(set(dirs))
    multi = Counter()
    short = tested = 0
    for row in dirs:
        p,q = row.split()
        assert len(p)==len(q) and p[0]==q[0]=='1'
        assert {p[-1],q[-1]}=={'2','3'}
        assert all(int(a)*int(q[-1])%5==int(b) for a,b in zip(p,q[::-1]))
        b = gcd(*(j for j,c in enumerate(p) if c!='0'))
        if len(p)==2:
            short += 1
        elif b>1:
            multi[b] += 1
        else:
            tested += 1
    a=read(root/(label+'-run.txt'))
    b=read(root/(label+'-audit.txt'))
    assert a[:-1]==b[:-1]==[f'multiple {i} {multi[i]}' for i in sorted(multi)]
    native=a[-1].split()
    other=b[-1].split()
    def number(v,k):
        return int(v[v.index(k)+1])
    assert number(native,'closed')==number(other,'paths')==0
    assert number(native,'small')==number(other,'linear')==short
    assert number(native,'end')==number(other,'tested')==tested
    assert number(other,'repeated')==sum(multi.values())
    assert number(other,'directions')==len(dirs)
    assert number(native,'query')==number(other,'queries')
    assert number(native,'fix')==number(other,'fixed')
    assert number(native,'starts')==number(other,'starts')
    expected={'seed':(64650,58472,382904,389758,759116),
              'anchor':(11960,11892,74484,81904,170484)}
    assert (len(dirs),tested,number(other,'fixed'),number(other,'queries'),
            number(other,'starts'))==expected[label]
    print(label,other[-4:],flush=True)


def five(root, replay):
    python(root,ROOT/'cover.py',output='cover.out')
    equal(root/'factors.txt',root/'cover.out')
    signed_sets(root,projections5(root),5)
    python(root,AUDIT/'compare.py','pairs','--five',
           inp='seeds.txt',output='seed-check.txt')
    equal(root/'pair-match.log',root/'seed-check.txt')
    assert read(root/'seed-check.txt')[-1]==(
        'exact signed set 129192 directions 64650 all norms and determinants verified')
    python(root,FIVE/'extract.py',inp='anchors.txt',output='ratios.txt',diag='audit.log')
    assert read(root/'audit.log')==['anchors 12102 directions 11960']
    equal(root/'anchor-directions.txt',root/'ratios.txt')
    stats=read(root/'classes.txt')
    assert stats[0]=='records 3380 jobs 55692 feasible 39718 targets 35230'
    assert [int(v.split()[1]) for v in stats[1:]]==list(range(9,34))
    assert stats[-1].endswith('hits 12102 unique 12102')
    assert read(root/'trials.txt')==[
        'records 3380 jobs 55692 feasible 39718 anchor targets 35230 spans 1077341 '
        'nodes 1872175225 forced 372599879 norms 12102 accepted 12102']
    for label in ['seed','anchor']:
        path5(root,label)
    if not replay:
        return
    p=root/'run'
    p.mkdir()
    cap=compile_cpp(p,FIVE/'capacity.cpp')
    launch(p,cap,inp=root/'integral.txt',output='selected.txt',diag='capacity.txt')
    equal(root/'selected.txt',p/'selected.txt','set')
    equal(root/'capacity.txt',p/'capacity.txt')
    if replay!='full':
        return
    # Regenerate the first seed file with the same executable boundary.
    first=compile_cpp(p,ROOT/'seeds.cpp')
    launch(p,first,7,27,output='first',diag='diag')
    later=compile_cpp(p,FIVE/'seeds.cpp')
    launch(p,later,28,33,output='last',diag='diag')
    (p/'seeds.txt').write_bytes((p/'first').read_bytes()+(p/'last').read_bytes())
    equal(root/'seeds.txt',p/'seeds.txt')
    words=compile_cpp(p,FIVE/'words.cc')
    launch(p,words,output='words.log')
    equal(root/'words.log',p/'words.log','words')
    equal(root/'pairs.txt',p/'pairs.txt')
    equal(root/'directions.txt',p/'directions.txt')
    powers=compile_cpp(p,FIVE/'powers.cpp')
    launch(p,powers,170,5,4,'bits',output='projections.txt',diag='diag')
    equal(root/'projections.txt',p/'projections.txt')
    assert (p/'bits').stat().st_size==973078528
    assert sha(p/'bits')==read(root/'bits.sha256')[0]
    signs=compile_cpp(p,FIVE/'signs.cpp')
    launch(p,signs,root/'factors.txt','bits','projections.txt',
           output='integral.txt',diag='counts.txt')
    equal(root/'integral.txt',p/'integral.txt','set')
    equal(root/'counts.txt',p/'counts.txt')
    (p/'factors.txt').write_bytes((root/'factors.txt').read_bytes())
    join=compile_cpp(p,FIVE/'join.cpp')
    launch(p,join,output='tower.txt')
    equal(root/'tower.txt',p/'tower.txt','tower')
    for x,y in [('keys5','matched'),('int5','integral'),('chosen5','selected')]:
        equal(root/(y+'.txt'),p/(x+'.txt'),'set')
    anchor=compile_cpp(p,FIVE/'anchors.cpp')
    cls=compile_cpp(p,FIVE/'classes.cpp')
    launch(p,anchor,inp='selected.txt',output='trials')
    launch(p,cls,inp='chosen5.txt',output='classes',diag='class-count')
    equal(root/'anchors.txt',p/'anchors.txt')
    equal(root/'anchors.txt',p/'classes')
    # Signed input order affects cache timings but leaves the final totals unchanged.
    assert [read(p/'trials')[-1].split(' CPU ')[0]]==read(root/'trials.txt')
    assert [s.split(' CPU ')[0] for s in read(p/'class-count')]==stats
    first=compile_cpp(p,FIVE/'supports.cpp')
    second=compile_cpp(p,FIVE/'edges.cpp')
    for label,mode,lst in [('seed','seeds','directions.txt'),('anchor','anchors','anchor-directions.txt')]:
        launch(p,first,mode,inp=mode+'.txt',output='walk',diag='diag')
        equal(root/(label+'-run.txt'),p/'walk')
        launch(p,second,inp=root/lst,output='walk2',diag='diag')
        equal(root/(label+'-audit.txt'),p/'walk2')


def main():
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--rerun',choices=('small','full'))
    parser.add_argument('--part',choices=('binary','long','six','signed','five'))
    args=parser.parse_args()
    with TemporaryDirectory() as tmp:
        base=Path(tmp)
        powers=unpack(base,'binary')
        if args.part in (None,'binary'):
            binary(powers,args.rerun)
        for name in ('long','six'):
            if args.part in (None,name):
                graph(unpack(base,name),name=='six',args.rerun)
        if args.part in (None,'signed'):
            signed(unpack(base,'signed'),powers,args.rerun)
        if args.part in (None,'five'):
            five(unpack(base,'five'),args.rerun)
    print('Verified',args.part or 'all groups',args.rerun or 'from saved records')


if __name__=='__main__':
    main()
