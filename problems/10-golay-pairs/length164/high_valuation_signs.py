"""Verify emitted halves against arbitrary physical partitions and classify the signs."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from high_valuations import generate,J,product
from search116 import parity_space,regular_masks
from golay_support import star
from signs_mod8 import classify
from fold_signs import character_solve,sign_equations


def check(folder,e):
    halves={}
    stages=[]
    total_seen=0
    for r in range(3):
        prefix=folder/f'{e}-{r}'
        start,end,invalid,unique,emitted=map(int,prefix.with_suffix('.log').read_text().split())
        assert start==0 and end==1<<20
        assert invalid+emitted==end if e==1 else invalid==0 and unique+emitted==end
        basis=generate(e,r,2-r)
        count=0
        for line in prefix.with_suffix('.rows').read_text().splitlines():
            code,hi,lo,dim=line.split()
            gray=int(code)^(int(code)>>1)
            b=basis[0]
            for j,v in enumerate(basis[1:]):
                if gray>>j&1:b^=v
            assert b==(int(hi,16)<<64)|int(lo,16)
            if b in halves:
                assert halves[b]==int(dim)
            halves[b]=int(dim)
            count+=1
        assert count==emitted
        total_seen+=emitted
        stages.append([r,invalid,unique,emitted])
    regular=regular_masks(164)
    counts=Counter()
    for b,dim in sorted(halves.items()):
        s=b|((b if e==2 else J^b)<<82)
        if s in regular:
            counts['regular_first']+=1
            continue
        aff=parity_space(s,164)
        assert aff is not None and len(aff[1])==dim
        part,steps=aff
        for i in range(1<<dim):
            if i:part^=steps[(i&-i).bit_length()-1]
            t=(s^part)|star(part,164)
            assert t&1 and product(s,t)==product((1<<164)-1,s&t)
            if t in regular:
                counts['regular_second']+=1
                continue
            status,_=classify(164,s,t,20)
            if status=='unknown':
                witness=character_solve(sign_equations(164,s&~t,s&t))
                status='character' if witness is None else 'signs'
            if status in ('signs','odd'):
                raise ValueError((status,hex(s),hex(t)))
            counts[status]+=1
    return dict(e=e,stages=stages,emitted_with_multiplicity=total_seen,
                distinct_emitted=len(halves),outcomes=dict(sorted(counts.items())))


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    parser.add_argument('e',type=int,choices=(1,2))
    args=parser.parse_args()
    print(json.dumps(check(args.folder,args.e)))
