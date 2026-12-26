"""Count triples of binary mask parameters passing necessary sign tests.

The small subgroups are part of the inclusion-exclusion calculation.
The two 64-bit fingerprints in each program use its own quotient basis.
Only the three integer counts are compared between programs.
"""
from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from pathlib import Path
import json
import subprocess

if not __debug__:
    raise SystemExit('Enable assertions.')

E=Path(__file__).resolve().parents[1]/'evidence'
PROGRAMS=('symmetric_parity','check_symmetric_parity')
Q=2**18-1
SUB=(511,63,7,513,9)


@cache
def weights():
    seen=set()
    sizes=[]
    for j in range(Q):
        if j in seen:continue
        orbit={j*s*pow(2,i,Q)%Q for i in range(18) for s in (1,-1)}
        assert min(orbit)==j and 36%len(orbit)==0 and seen.isdisjoint(orbit)
        seen.update(orbit)
        sizes.append(len(orbit))
    assert len(sizes)==7316 and len(seen)==Q
    return sizes


def population(f):
    # Fixed by an involution or an element of order three, or
    # interchanged with the inverse by the involution.
    return f[Q]-f[511]-f[63]+f[7]-f[513]+f[9]


def verify():
    records=json.loads((E/'symmetric-parity.json').read_bytes())
    bound={}
    mass={}
    one={}
    W=weights()
    n=len(W)
    for d in SUB+(Q,):mass[d]=d**3
    expected={(0,n,d)for d in SUB}|{(i,i+1,Q)for i in range(n)}
    assert len(records)==len(expected)
    for row in records:
        assert len(row)==10 and all(type(y) is int for y in row)
        l,r,d,total,w,c,*hashes=row
        expected.remove((l,r,d))
        assert total==(d*d*W[l] if d==Q else d**3)
        assert 0<=c<=w*d<=total and all(0<=z<2**64 for z in hashes)
        bound[d]=bound.get(d,0)+c
        one[d]=one.get(d,0)+w
    assert not expected
    all_masks,rem=divmod(population(mass),36)
    assert not rem and all_masks==500394224531964
    number,rem=divmod(population(bound),36)
    assert not rem and number==15337528490470
    print('Symmetric masks',all_masks,'upper bound',number)
    for d in (Q,)+SUB:print('subgroup',d,mass[d],one[d],bound[d])
    return records


def result(row,which):
    return 'range '+' '.join(map(str,row[:6]+row[6+2*which:8+2*which]))


def run(path,folder,rows,which,sample):
    key=sha256(path.read_bytes()).hexdigest()
    f=folder/('symmetric-'+key+'.jsonl')
    used=set()
    def accept(j,line):
        assert 0<=j<len(rows) and j not in used
        assert result(rows[j],which)==line
        used.add(j)
    if f.exists():
        for b in f.read_bytes().splitlines(keepends=True):
            assert b.endswith(b'\n')
            accept(*json.loads(b))
    todo=[i for i,row in enumerate(rows) if i not in used and
          (not sample or row[2]!=Q or row[0] in (0,1,29))]
    if not todo:return
    with f.open('a') as log,(folder/('symmetric-'+key+'.log')).open('ab') as err,subprocess.Popen(
            [path],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=err,text=True) as p:
        assert p.stdout.readline().split()==['catalogue','7316']
        for i in todo:
            p.stdin.write(' '.join(map(str,rows[i][:3]))+'\n')
            p.stdin.flush()
            v=p.stdout.readline().strip()
            accept(i,v)
            log.write(json.dumps([i,v])+'\n')
            log.flush()
            if len(used)%100==0:print(path.name,len(used),flush=True)
        p.stdin.close()
        assert not p.stdout.read() and p.wait()==0


def replay(state,sample=False):
    rows=verify()
    for j,file in enumerate(PROGRAMS):run(state.compile(file),state.folder,rows,j,sample)
    print('Matched sample counts' if sample else 'Matched all counts')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path)
    parser.add_argument('--sample',action='store_true')
    args=parser.parse_args()
    if args.cache:
        from replay import Replay
        replay(Replay(args.cache),args.sample)
    else:
        assert not args.sample
        verify()
