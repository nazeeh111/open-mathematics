from pathlib import Path
from collections import Counter
import re
if not __debug__: raise SystemExit('use assertions')
pattern=r'edges (\d+) sides (\d+) (\d+) incidence (\d+) orientations (\d+) admissible (\d+) distinct (\d+) methods (\d+) (\d+) (\d+) (\d+) proper subsets (\d+) failures (\d+)'
records=[]
counter=Counter()
for line in Path('terminal-cuts.txt').read_text().splitlines():
    if line.startswith('core '):
        head,b=line.split(' method ')
        rows=tuple(map(int,head.split()[1:]))
        mode,mask=map(int,b.split(' subset '))
        assert mode in (1,2,3) and mask>0
        assert all(v<1<<len(rows) and v>>i&1==0 for i,v in enumerate(rows))
        assert all((rows[i]>>j ^ rows[j]>>i)&1 for i in range(len(rows)) for j in range(i))
        counter[rows,mode,mask]+=1
    else:
        rec=list(map(int,re.fullmatch(pattern,line).groups()))
        m,p,q,_,_,_,seen,a,b,c,d,h,f=rec
        assert not d and not f and seen==a+b+c
        assert h==sum(counter.values())
        assert all(len(rows)==p+q and mask<2**m-1 and count==1 for (rows,mode,mask),count in counter.items())
        assert not c or p<=4
        records.append(rec)
        counter.clear()
assert not counter and len(records)==9
other=[list(map(int,s.split())) for s in Path('terminal-orbits.txt').read_text().splitlines() if not s.startswith('TOTAL')]
assert [r[:7] for r in records]==other
assert list(map(sum,zip(*[r[3:] for r in records])))==[78,3511296,18347,3024,2831,165,28,0,45,0]
print('Verified all 3024 cases in nine groups. No diagnostic, no failure and 45 proper subsets.')
