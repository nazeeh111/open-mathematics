"""End-to-end certificate replay, using only Python 3 and a C++17 compiler.

Run from the folder containing this program using Python 3.10+ and a
C++17 compiler. No third-party Python modules or network access are used.

  python3 -B replay.py --extended
  python3 -B sheet.py certificates/six-6802.json --cells > six.json
  python3 -B verify.py six.json --minimum 6
  python3 -B walk.py certificates/six-6802-seeds.json
  python3 -B join.py 105 > joined.json
  python3 -B walk.py joined.json
  python3 -B rows.py 3 5
  python3 -B spine_check.py
  python3 -B row_obstruction.py
  python3 -B walk.py certificates/diagonal-105-seeds.json --pieces 15 --minimum 7
  python3 -B offsets.py --through 420 --minimum 7
  python3 -B staircase.py 3 5 --separate-directions > family.json
  python3 -B sheet.py family.json --size
  python3 -B two.py --k 8 > eight.json
  python3 -B verify.py eight.json --pieces 2 --minimum 8
  python3 -B snakes.py --k 8 > paths.json
  python3 -B physical.py paths.json --pieces 2 --minimum 8 --mirror
  python3 -B path_check.py
  sh formal/check.sh

The first command reproduces the explicit disks, verifies their physical
maps and enumerates all integer grid targets for the 6,802-square disk.
The staircase code checks 81 parameter pairs without expanding their cells.
The --k options of two.py and snakes.py give disjoint congruent pieces. The upper
bound rules out an unbounded family on a single disk. Seven is not claimed.
The row example checks seven arithmetic matchings and a failed width test.
For seven targets with 418 cells the digital construction uses 418 separate
pieces. The diagonal construction uses a 404-cell disk and 14 separate squares.
For any pair of these boxes spine.py completes the same 314-cell strip to a disk.

Each piece lists the lower-left vertices of its unit squares. A chart
[A,B,u,v] maps to a box with dimensions 1, A-1 and B-1, after subtracting
the offset (u,v). Seed files replace the chart with the three images of
the lower-left, lower-right and upper-left corners of the first square of
each piece. They can be checked without the periodic formula.

Use Lean 4.19.0 for the optional final command. The theorem
Nets.Grid.negative_answer in formal/EdgeMap.lean covers all maps satisfying
the directed-edge conditions. ProbeCost.lean checks the sharper numerical
recurrence. The integral estimates are outside its scope. SixPanels.lean checks
the six physical surface maps on one list of distinct squares. Layers.lean
and Six.lean verify the run tree and both tests excluding point contacts.
The geometric disk argument is separate. TwoPanels.lean proves the
corresponding surface coverage for arbitrarily many boxes on two pieces.
PathPanels.lean verifies the reflected pair. PathJoin.lean checks the
rank formula and recovers the factorization under the local chart conditions.
Heights.lean proves that a staircase sign profile admits at most two
proper heights of a given type. The reduction from arbitrary foldings
at sufficiently large scale to those profiles is a geometric proof.
"""
import argparse
from copy import deepcopy
import json
from math import gcd, prod
from itertools import combinations
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import diagonal
import edges
import join
import illustrate
import path_check
import snakes
import lean_input
import physical
import offsets
import probe
import rows
import row_obstruction
import sheet
import staircase
import spine
import spine_check
import tours
import two
import verify
import walk


ROOT = Path(__file__).resolve().parent
CERT = ROOT / 'certificates'
SIX = [(1,5,566),(1,8,377),(1,13,242),(1,17,188),(1,26,125),(1,41,80)]


def expect(ok, text):
    if not ok:
        raise ValueError(text)


def announce(line):
    print(line,flush=True)


def read(path):
    return json.loads(path.read_text(encoding="ascii"))


def normalized(value):
    return json.loads(json.dumps(value))


def reject(test, name):
    try:
        test()
    except ValueError:
        return
    raise ValueError('Bad input was accepted by '+name)


def process(args, data=None, ok=True):
    task = subprocess.run(args, input=data, cwd=ROOT, capture_output=True, text=True)
    if ok:
        expect(task.returncode == 0, f'{args} returned {task.returncode}\n{task.stderr}')
    else:
        expect(task.returncode == 1 and task.stderr.startswith('Rejected: '),
               f'{args} did not reject the input cleanly (status {task.returncode})\n{task.stderr}')
    return task.stdout


def check_maps(doc, pieces, k, dest):
    cell_count, joins, triples = verify.verify(doc,pieces,k)
    expect(physical.replay(doc,pieces,k,dest)==(cell_count,k),'physical counts')
    seeds = read(dest)
    expect(walk.check(seeds,pieces,k)==(cell_count, joins, triples),'seed replay')
    announce(f'Checked {pieces} disk(s), {cell_count:,} squares, {joins:,} joins, {k} targets.')
    return triples, seeds


def recipe(path):
    # Independent transcription of the printed recipe. Only the scanline
    # expansion of the resulting loop uses the generator in sheet.py.
    data = [('E','N',33,'E',(2,21)), ('W','S',118,'S',(19,36,53,72,87,102)),
            ('W','S',116,'W',(2,17,32,49,68,85,102)), ('E','N',1,'N',())]
    words = {}
    for name,(h,v,k,first,repeat) in zip('ABCD', data):
        s = first
        for j in range(2,k+1):
            s += s[-1] if j in repeat else h if s[-1]==v else v
        words[name] = s+v+h+s[::-1]
        words[name.lower()] = s+h+v+s[::-1]
    letters = 'Abab ABAB abaB ABCD caCD cACd acAD caCD cACd aCAD caCd cACd aCAc'.replace(' ','')
    turn = str.maketrans('ENSW','WSNE')
    outline = ''.join(words[ch] if i%2==0 else words[ch].translate(turn)
                      for i,ch in enumerate(letters))
    expect(len(outline)==6972 and path==outline,'printed recipe disagrees with generator')


def join_input(doc):
    p, = doc['pieces']
    return str(len(p))+'\n'+''.join(f'{x} {y}\n' for x,y in p)


def outline_input(path,charts):
    return path+'\n'+str(len(charts))+'\n'+''.join(' '.join(map(str,t))+'\n' for t in charts)


def one(temp,cpp,extended):
    desc = read(CERT/'six-6802.json')
    path, charts = sheet.make(desc)
    recipe(path)
    expect(lean_input.generate()==(ROOT/'formal/Six.lean').read_text(encoding='utf-8'),
           'Lean sheet or charts disagree with the generator')
    announce('Regenerated all six Lean inputs from the boundary word.')
    doc = normalized(dict(pieces=[list(sheet.cells(path))],charts=charts))
    sizes,seeds = check_maps(doc,1,6,temp/'six.json')
    expect(offsets.decode(doc['pieces'])==((1,0),(2,1)), 'six-box axes')
    expect(sizes==SIX and seeds==read(CERT/'six-6802-seeds.json'),'seed mismatch')
    expect(illustrate.figure()==(ROOT/'six-boxes.svg').read_text(encoding='utf-8'),
           'illustration differs from the spatial assignments')
    result = tours.process(seeds)
    expect(normalized(result)==read(CERT/'six-6802-tours.json'),'tour mismatch')
    expect({tuple(r['box']) for r in result['tours']}==set(SIX),'wrong intrinsic lengths')
    announce('Recovered all six triples from the glued sheet and reproduced both certificates.')
    unit = edges.edge_lists(seeds)
    expect(len(unit['turns'])==6972 and len(unit['records'])==6,'perimeter mismatch')
    for rec in unit['records']:
        expect(len(set(rec['last']))==3487,'wrong number of incident classes')
    broken = deepcopy(unit['records'][0])
    broken['mate'][1] = 1
    reject(lambda: edges.validate(unit['turns'],broken),'damaged unit pairing')
    announce('Verified all 27,208 directed surface edges and 3,486 cut pairs per box.')

    bad = deepcopy(doc)
    bad['charts'][0][2] += 1
    dup = deepcopy(doc)
    dup['charts'][1] = dup['charts'][0]
    for item in (bad,dup):
        reject(lambda: verify.verify(item),'residue replay')
        reject(lambda: physical.replay(item,1,1),'corner replay')
    displaced = deepcopy(seeds)
    displaced['targets'][0][1][0][0][0] += 1
    reject(lambda: walk.check(displaced),'seed propagation')
    wrong_tour = deepcopy(result['tours'][0])
    wrong_tour['plan'][0][0] += 1
    flat = tours.paper(map(tuple,seeds['pieces'][0]))
    reject(lambda: tours.reconstruct(flat,wrong_tour),'corrupted tour')
    reject(lambda: walk.check(seeds,1,7),'unearned seventh target')

    if cpp:
        programs = {}
        for name in ('allboxes','contour','joins','slant','path_census'):
            dest = temp/name
            process([os.environ.get('CXX','c++'),'-std=c++17','-O3',name+'.cpp','-o',str(dest)])
            programs[name] = str(dest)
        run = [programs['contour'],'6']
        out = process(run,outline_input(path,charts))
        expect('6 distinct boxes' in out,'expected six physical assignments')
        process(run,outline_input(path[1:],charts),False)
        process(run,outline_input(path,bad['charts']),False)
        result = process([programs['allboxes']],join_input(doc))
        expect(result==(CERT/'six-6802-census.txt').read_text(),'census differs')
        announce(result.splitlines()[-1])
        if extended:
            for name in ('compact-6','connected-6','connected-6b'):
                p,c = sheet.make(read(CERT/(name+'.json')))
                announce(name+'  '+process(run,outline_input(p,c)).splitlines()[-1])
    joined(programs if cpp else {})
    paths(temp,programs if cpp else {},extended)
    announce('Rejected changed offsets, a repeated box, a damaged seed, a wrong seam, and a claim of seven.')


def joined(programs):
    """Compare explicit maps, propagated maps and the complementary-pair census."""
    for m in (3,5,9,15,35,105):
        doc = normalized(join.generate(m))
        if m==105:
            expect(read(CERT/'join-105-seeds.json')==doc,'joined disk seed mismatch')
        for dims,image in join.formulas(m).items():
            pending=set(physical.shell(dims))
            for x,y in doc['pieces'][0]:
                corners=((x,y),(x+1,y),(x+1,y+1),(x,y+1))
                t=physical.tile(tuple(image[q] for q in corners))
                expect(t in pending,'joined map overlap')
                pending.remove(t)
            expect(not pending,'incomplete joined map')
        for turn in (1,2,3):
            actual=normalized(join.generate(m,turn))
            size,links,targets=walk.check(actual,1,2)
            expect(size==12*m-2 and len(targets)==2,'joined disk')
            if turn==1:
                part=two.generate(m)['pieces'][0]
                cells=set(map(tuple,part))
                inner=sum((x+1,y) in cells for x,y in cells)+sum((x,y+1) in cells for x,y in cells)
                expect(links==2*inner+1,'quarter-turn join must use one side')
    announce('Checked the two vertex formulas and 18 intact-strip joins.')
    if not programs:
        return
    u=two.generate(105)['pieces'][0]
    data=join_input({'pieces':[u]})
    census=process([programs['joins']],data)
    expect(census==(CERT/'join-105-census.txt').read_text(),'intact-strip census differs')
    expect('Upper 2\n' in census,'wrong intact-strip upper bound')
    poses=[tuple(map(int,l.split('|')[0].split()[1:])) for l in census.splitlines() if l.startswith('Pose ')]
    expect(poses==join.placements(105),'wrong maximizing placements')
    tilt=process([programs['slant']],data)
    expect(tilt==(CERT/'join-105-oblique.txt').read_text(),'oblique census differs')
    expect(tilt.endswith('Tested 6 oblique cases. Surviving cases 0.\n'),'oblique upper bound')
    for p in (4,6):
        # An independent positive control. Replace each square of a cube
        # net by the grid centers in a square with side vector (p,1).
        d=p*p+1
        chip=[(x,y) for x in range(-1,p) for y in range(p+1)
              if 0<p*(2*x+1)+2*y+1<2*d and 0<p*(2*y+1)-2*x-1<2*d]
        expect(len(chip)==d,'wrong control tile')
        macro=[(0,0),(1,0),(2,0),(3,0),(1,1),(1,-1)]
        patch=[(p*x-y+i,x+p*y+j) for x,y in macro for i,j in chip]
        physical.polygon(patch)
        raw=process([programs['slant'],'--cube',str(p),'1'],join_input({'pieces':[patch]}))
        expect(raw.endswith(f'{p} 1 0\n{p} -1 24\n'),'oblique cube control failed')
    announce('The two intact 629-square strips attain two boxes in exactly three placements.')
    announce('Excluded six oblique cases and recovered both positive controls.')


def path_placements(census,left):
    """Check the planar union and a physical map for every reported pose."""
    found = set()
    for line in census.splitlines():
        if not line.startswith('Pose '):
            continue
        motion,dimensions = line.split('|')
        r,s,u,v = key = tuple(map(int,motion.split()[1:]))
        expect(key not in found and r in range(4) and abs(s)==1,'invalid path pose')
        found.add(key)
        right = []
        for x,y in left:
            y *= s
            for _ in range(r):
                x,y = -y,x
            right.append((x+u,y+v))
        thickness,a,b = map(int,dimensions.split())
        expect(thickness==1 and left[0]==[1,0],'starting cell or thickness')
        # The theorem permits either order of the chart axes. Use the chart
        # only on the starting cell and propagate across the entire union.
        for w,h in ((a,b),(b,a)):
            seed = [physical.position(x,y,w+1,h+1,0,0) for x,y in ((1,0),(2,0),(1,1))]
            try:
                walk.check({'pieces':[left+right],'targets':[[[1,w,h],[seed]]]})
            except ValueError:
                continue
            break
        else:
            raise ValueError('no disk and map for '+line)
    expect(len(found)==256,'incomplete path placements')
    announce('Reconstructed all 256 joined disks in the M=105 path census.')


def paths(temp, programs, extended):
    """Check the two unbranched paths and the attainment example."""
    for m in (3,5,9,15,21,35,45,105):
        for make in (snakes.generate,snakes.joined):
            doc = normalized(make(m))
            pair = make is snakes.generate
            count = 2 if pair else 1
            k = len(doc['charts'])
            # Compute the coordinates independently from the rank r.
            left = [[1+(r+1)//4+r//4,(r+2)//4+(r+3)//4] for r in range(8*m-1)]
            right = [[y+(2*m if pair else -2),x] for x,y in left]
            expected = [left,right] if pair else [left+right]
            expect(doc['pieces']==expected, 'path coordinates')
            d = [i for i in range(1,m+1) if m%i==0 and gcd(i,m//i)==1] if pair else [1]
            expect(doc['charts']==[[2*i,4*(m//i),0,0] for i in d], 'path dimensions')
            area,links,triples = verify.verify(doc,count,k)
            expect(area==16*m-2 and links==16*m-4+(0 if pair else 8*m-3), 'path contacts')
            dest = temp/f'path-{m}-{count}.json'
            expect(physical.replay(doc,count,k,dest,mirror=pair)==(area,k),'path charts')
            seeds = read(dest)
            expect(walk.check(seeds,count,k)==(area,links,triples),'path seeds')
            if pair and m==105:
                expect(seeds==read(CERT/'paths-8-seeds.json'),'path certificate differs')
                if programs:
                    result=process([programs['joins']],join_input({'pieces':[left]}))
                    expect(result==(CERT/'paths-105-census.txt').read_text(),'path join census')
                    expect('Shapes 33\nSupport 1x256\nUpper 1\n' in result,'path support')
                    if extended:
                        path_placements(result,left)
    reject(lambda: physical.replay(snakes.generate(3),2,2),'reflected pieces as translates')
    reject(lambda: physical.replay(two.generate(3),2,2,mirror=True),'translates as reflected paths')
    reject(lambda: snakes.joined(2),'invalid parameter')
    reject(lambda: verify.verify(snakes.joined(3),1,2),'second box after joining')
    wrong = snakes.generate(9)
    wrong['charts'] = [[6,12,0,0]]
    reject(lambda: physical.replay(wrong,2,1,mirror=True),'noncoprime path chart')
    announce('Checked eight reflected path pairs and eight connected one-box joins.')
    proof = (CERT/'path-census.txt').read_text()
    if programs:
        expect(process([programs['path_census']])==proof,'finite path census differs')
        announce('Path census matched all 198 cases. No complementary pair of opposite colors.')
    if extended:
        expect(path_check.census()==proof,'independent path census failed')
        announce('Independent three-dimensional transport reproduced all 1,179,808 starts.')


def multiple(temp):
    for k,m in [(8,105),(16,1155)]:
        actual = normalized(two.generate(two.parameter(k)))
        expect(actual==read(CERT/f'two-{k}.json'),'two-piece regeneration')
        expect(two.parameter(k)==m,'incorrect product of primes')
        check_maps(actual,2,k,temp/f'seeds-{k}.json')
        reject(lambda: verify.verify(actual,1,k),'one-piece claim')
    cases = 0
    for m in range(3,100,2):
        d = normalized(two.generate(m))
        good = {i for i in range(1,m+1) if m%i==0 and gcd(i,m//i)==1}
        expect({q[0]//3 for q in d['charts']}==good,'wrong divisors')
        verify.verify(d,2,len(good))
        cases += len(good)
    wrong = normalized(two.generate(9))
    wrong['charts'] = [[9,6,0,0]]
    reject(lambda: verify.verify(wrong,2),'not coprime at M=9')
    reject(lambda: physical.replay(wrong,2,1),'physical, not coprime')
    announce(f'Checked {cases} coprime factorizations for odd M from 3 to 99. Rejected d=e=3.')


def sharp(temp):
    d = read(CERT/'sharp.json')
    _,seeds = check_maps(d,1,2,temp/'sharp.json')
    unit = edges.edge_lists(seeds)
    small = (ROOT/'formal/Small.lean').read_text(encoding='utf-8')
    printed = [json.loads(v) for v in re.findall(r'\[[-0-9,]{20,}\]',small)]
    expected = [unit['turns']]
    for r in unit['records']:
        expect(r['start']==1,'Lean root')
        expected.extend([r['mate'],r['last']])
    expect(printed==expected,'Lean input tables differ from physical replay')
    announce('Both uncompressed seam lists agree exactly with Small.lean.')
    classes = {}
    for x,y in d['pieces'][0]:
        for sg in (1,-1):
            a,r = divmod(sg*x,6)
            b,t = divmod(sg*y,4)
            classes.setdefault((r,t),[]).append((a%3,b%3))
    for i in (0,9):
        for j in (0,6):
            classes[i%6,j%4].append((i//6,j//4))
    signs = {}
    for pos,tab in classes.items():
        sign, = [v for v in (1,-1) if len({(j-v*i)%3 for i,j in tab})==1]
        signs[pos] = sign
    expect(len(signs)==24 and {k for k,v in signs.items() if v<0}=={(0,2),(3,0)},'wrong slopes')
    announce('The sharp example has two negative and twenty-two positive classes.')


def check_offsets(temp):
    """Compare dyadic decoding, two different offsets, and digit reversal."""
    example = read(CERT/'offsets-34.json')
    sizes, _ = check_maps(example,1,2,temp/'offsets-seeds.json')
    expect(sizes==[(1,1,8),(1,2,5)], 'offset example')
    expect(len({(x%3,y%2) for a,b,x,y in example['charts']})==2, 'two distinct offsets')
    for data in (example, two.generate(105), snakes.generate(105)):
        for dx,dy in ((0,0),(-71,83),(16,-1)):
            translated = [[[x+dx,y+dy] for x,y in s] for s in data['pieces']]
            axes = offsets.decode(translated)
            for a,b,x,y in data['charts']:
                p,q = a & -a, b & -b
                expect(((p,(x+dx)%p),(q,(y+dy)%q))==axes, 'axis recovery')
    reject(lambda: offsets.decode([[[0,0],[0,1],[0,2],[0,3]]]), 'column imbalance')
    expect(offsets.digit_permutation(9)==[0,3,7,1,4,5,8,2,6], 'centered ternary digits')
    count = 0
    table = []
    for n in range(1,421):
        v = 0
        while n % (2 << v) == 0:
            v += 1
        for alpha in range(v+1):
            expected = {(a,n//a) for a in range(2,n//2+1) if n%a == 0 and
                        a & -a == 1 << alpha and (2*alpha != v or a <= n//a)}
            expect(offsets.options(n,alpha)==sorted(expected), 'divisor allocation')
            if len(expected)>=7 and 2*alpha <= v:
                table.append((n,alpha,v-alpha,sorted(expected)))
            if not expected or n>45 and n not in (72,108,162,210,315,420):
                continue
            sample = offsets.separated(n,alpha)
            cells, joins, targets = verify.verify(sample,2*n-2,len(expected))
            expect((cells,joins,len(targets))==(2*n-2,0,len(expected)), 'separated squares')
            expect(offsets.decode(sample['pieces'])==((1<<alpha,0),(1<<(v-alpha),0)),
                   'power allocation')
            count += 1
    expect(table==list(offsets.table(420)), 'area table')
    expect([row[0] for row in table]==[210,270,330,378,390,420], 'first products')
    expect(all(len(row[-1])==7 for row in table), 'first seven-target allocations')
    cells = offsets.separated(210,0)
    check_maps(cells,418,7,temp/'offsets-disjoint.json')
    reject(lambda: verify.verify({'pieces':[sum(cells['pieces'],[])],
                                  'charts':cells['charts']},1,7), 'disconnected squares')
    announce(f'Checked {count} digital constructions. Seven targets at area 418 use 418 separate squares.')



def check_diagonal(temp):
    for invalid in ((), (3,), (1,3), (3,6), (5,15), (3,3,5), (3.0,5)):
        reject(lambda: diagonal.construction(invalid), 'factor list')
    for factors in ((3,5), (5,9), (3,5,7), (11,3,5), (5,7,9), (3,5,7,11)):
        doc = diagonal.construction(factors)
        count = 2**len(factors)-1
        m = prod(factors)
        parts = m//max(factors)
        sizes = [len(p) for p in doc['pieces']]
        expect(sizes==[4*m-1-parts]+[1]*(parts-1), 'diagonal component sizes')
        triples, seeds = check_maps(doc,parts,count,temp/f'diagonal-{m}.json')
        expected = {tuple(sorted((1,d-1,2*(m//d)-1))) for d in range(2,m+1)
                    if m%d==0 and all(d%n==0 or gcd(d,n)==1 for n in factors)}
        expect(set(triples)==expected, 'diagonal boxes')
        if m==105:
            expect(seeds==read(CERT/'diagonal-105-seeds.json'), 'diagonal seed file')
            merged = {'pieces':[sum(doc['pieces'],[])], 'charts':doc['charts']}
            reject(lambda: verify.verify(merged,1,7), 'loose squares merged with disk')
            drop = deepcopy(seeds)
            drop['pieces'].pop()
            reject(lambda: walk.check(drop,parts,7), 'missing loose square')
    announce('At area 418 the diagonal disk uses 404 squares. Fourteen others stay separate.')

def check_spine(temp):
    for case in [(10,2,5),(9,3,9),(15,3,3),(15,1,5),(15,7,3),(15,3,5,1)]:
        reject(lambda: spine.disk(*case), 'invalid disk parameters')
    total = 0
    for m in (15,45,105):
        legal = [d for d in range(2,m+1) if m%d==0 and gcd(d,m//d)==1]
        for a,b in combinations(legal,2):
            g = gcd(spine.center(m,a)-spine.center(m,b),m)
            count = 1 << (g-1)
            reject(lambda: spine.disk(m,a,b,count), 'index too large')
            samples = sorted({0,count//2,count-1})
            seen = set()
            for i in samples:
                doc = spine.disk(m,a,b,i)
                key = frozenset(map(tuple,doc['pieces'][0]))
                expect(key not in seen and len(key)==4*m-2, 'distinct indexed disks')
                seen.add(key)
                n,joins,sizes = verify.verify(doc,1,2)
                dest = temp / f'pair-{m}-{a}-{b}-{i}.json'
                expect(physical.replay(doc,1,2,dest)==(n,2),'completion vertices')
                expect(walk.check(read(dest),1,2)==(n,joins,sizes),'completion edges')
                if m==105:
                    expect(set(spine_check.CORE)<=key,'missing strip cell')
                total += 1
    announce(f'Checked {total} indexed disk completions, including all 21 pairs at area 418.')
    spine_check.main()


def family():
    total = 0
    versions = 0
    for d in range(3,20,2):
        for e in range(3,20,2):
            expect(staircase.check(d,e)==8*d*e,'row matching')
            desc = staircase.template(d,e)
            h,k = staircase.parameters(d,e)
            s = 1024*h*k
            steps,area = sheet.costs(desc)
            expect(area==12*s*s*h*h-2,'staircase area')
            if d==e==3:
                expect(steps==11340767160,'staircase perimeter')
            total += rows.check(d,e)[0]
            left,right = rows.lists(d,e)
            offset = staircase.shear(k-3*h,h-1,k)
            for letter,expected in (('A',left),('D',right)):
                seq = []
                for x,y,r,sign in staircase.marks(d,e):
                    if r==letter:
                        a,b = staircase.shear(x,y,k)
                        seq.append((a-offset[0],b-offset[1],sign))
                expect(sorted(seq)==sorted(expected),'centered row labels')
            den = (1<<20)*k*h
            for t in (s,s+1,den//4,den//2-1,den//2,den//2+1,den-1,den,den+1,2*den):
                variant = staircase.template(d,e,t,separate=True)
                rows.shifted(d,e,t,variant)
                expect(sheet.costs(variant)[1]==12*t*t*h*h-2,'shifted area')
                if t==s:
                    expect(variant==desc,'offset at default scale')
                versions += 1
    announce('Checked 81 compact staircase descriptions without expanding their cells.')
    announce(f'Tested {total} ordered period pairs and {versions} perturbed scales.')


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--python-only',action='store_true',help='skip the C++ programs and their censuses')
    p.add_argument('--extended',action='store_true',help='also expand three larger six-box outlines and check every path census row independently')
    args = p.parse_args()
    if args.extended and args.python_only:
        p.error('--extended needs the C++ verifier')
    with TemporaryDirectory(prefix='sevenfold-replay-') as folder:
        temp = Path(folder)
        one(temp,not args.python_only,args.extended)
        multiple(temp)
        sharp(temp)
        family()
        row_obstruction.main()
        check_offsets(temp)
        check_diagonal(temp)
        check_spine(temp)
        m = tours.numerical_bound()
        announce('The independent integer bound starts with '+str(m)[:15]+f' and has {len(str(m))} digits.')
        q,h,e = probe.estimate()
        expect((q[3],h[2],e[4])==(72,48,54788064),'corner count')
        announce(f'The eight-corner upper bound is {q[8]:,}.')
    announce('All requested checks passed.')
