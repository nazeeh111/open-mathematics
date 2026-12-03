"""Independent quotient-variable dimensions and replay of complete residue scan."""
from pathlib import Path
from collections import Counter
import json
from hashlib import sha256
import sys
import argparse
import gzip

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from residue_four import F,G,product,remainder
from high_repeating_signs import contradiction


def quotient_dimension(empty,left,right):
    if empty==0:return None
    u=1
    for _ in range(left):u=product(u,F)
    for _ in range(right):u=product(u,G)
    variables=164-(u.bit_length()-1)
    cols=[u<<j for j in range(variables)]
    equations=[(1,1)]
    for k in range(82):
        row=sum((((c>>k)^(c>>(163-k)))&1)<<j for j,c in enumerate(cols))
        equations.append((row,1))
    for k in range(empty,164,4):
        row=sum(((c>>k)&1)<<j for j,c in enumerate(cols))
        equations.append((row,0))
    # Largest pivot, quotient variables: differs from mirror-variable low
    # pivot elimination in the generating program.
    pivots={}
    for row,rhs in equations:
        while row:
            k=row.bit_length()-1
            if k not in pivots:pivots[k]=(row,rhs);break
            old,bias=pivots[k];row^=old;rhs^=bias
        else:
            if rhs:return None
    return variables-len(pivots)


def direct_partners(s):
    J=(1<<164)-1
    columns=[(s<<j)^((J<<j) if s>>j&1 else 0) for j in range(164)]
    equations=[(1,1)]+[((1<<j)|(1<<(163-j)),1) for j in range(82)]
    for k in range(327):
        equations.append((sum(((col>>k)&1)<<j for j,col in enumerate(columns)),0))
    pivots={}
    for row,rhs in equations:
        while row:
            bit=row.bit_length()-1
            if bit not in pivots:pivots[bit]=(row,rhs);break
            old,value=pivots[bit];row^=old;rhs^=value
        else:assert not rhs
    def extend(value,affine):
        for bit in sorted(pivots):
            row,rhs=pivots[bit]
            if ((row&value).bit_count()%2)^(rhs if affine else 0):value^=1<<bit
        return value
    base=extend(0,True)
    ds=[extend(1<<j,False) for j in range(164) if j not in pivots]
    out=set()
    for choice in range(1<<len(ds)):
        t=base
        for j,delta in enumerate(ds):
            if choice>>j&1:t^=delta
        out.add(t)
    return out


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--log',type=Path,default=HERE/'residue_four.full.txt.gz')
    cli.add_argument('--output',type=Path,default=HERE/'.run/residue_four.audit.json')
    args=cli.parse_args()
    records=json.loads((HERE/'residue_four.spaces.json').read_text())
    for row in records:
        dim=quotient_dimension(row['empty'],row['f'],row['g'])
        assert dim==row.get('dimension'),row
        if not row['consistent']:continue
        values=[int(row['base'],16),*[int(x,16) for x in row['steps']]]
        base=values[0];directions=values[1:];empty=row['empty'];pivots={}
        assert base&1 and base^int(f'{base:0164b}'[::-1],2)==(1<<164)-1
        assert all(not(base>>j&1) for j in range(empty,164,4))
        for direction in directions:
            assert not direction&1 and direction==int(f'{direction:0164b}'[::-1],2)
            assert all(not(direction>>j&1) for j in range(empty,164,4))
            value=direction
            while value:
                bit=value.bit_length()-1
                if bit not in pivots:pivots[bit]=value;break
                value^=pivots[bit]
            assert value
        assert len(pivots)==dim
        # All constrained multiplicity2/3 spaces collapse to multiplicity4.
        for f,power in ((F,row['f']),(G,row['g'])):
            if power>=2:
                factor=product(product(f,f),product(f,f))
                assert all(remainder(x,factor)==0 for x in values)
    print('All16 affine dimensions agree with independent quotient-variable elimination; multiplicity collapse checked.')
    path=args.log
    lines=(gzip.open(path,'rt').read() if path.suffix=='.gz' else path.read_text()).splitlines()
    summaries=[];pairs=set();per_label=Counter();certificates=[]
    for line in lines:
        fields=line.split()
        if fields[0]=='pair':
            assert len(fields)==5
            label=int(fields[1],16);seed=int(fields[2]);a,b=int(fields[3],16),int(fields[4],16)
            empty,i=divmod(label,10)
            assert a&1 and b&1 and a^int(f'{a:0164b}'[::-1],2)==b^int(f'{b:0164b}'[::-1],2)==(1<<164)-1
            assert all(not(a>>j&1) for j in range(empty,164,4))
            assert product(a,b)==product((1<<164)-1,a&b)
            assert (a,b) not in pairs;pairs.add((a,b));per_label[label]+=1
            space=next(row for row in records if row['empty']==empty and row['f']==i)
            actual=int(space['base'],16);gray=seed^(seed>>1)
            for j,delta in enumerate(space['steps']):
                if gray>>j&1:actual^=int(delta,16)
            assert actual==a
            lags=contradiction(a,b)
            if lags is None:raise ValueError(('higher sign exception',hex(a),hex(b)))
            certificates.append([hex(a),hex(b),lags])
            continue
        assert fields[0]=='summary' and len(fields)==12,fields
        label,begin,end,enumerated,regular,no,feasible,partitions,regular_second,pending=map(int,fields[1:-1])
        assert begin==0 and enumerated==end
        assert enumerated==regular+no+feasible
        assert partitions==regular_second+pending and pending==per_label[label]
        summaries.append(dict(label=label,raw=enumerated,regular=regular,inconsistent=no,feasible=feasible,partitions=partitions,regular_second=regular_second,pending=pending,seconds=float(fields[-1])))
    if len(summaries)!=6:
        print(json.dumps(dict(complete=False,completed_spaces=len(summaries),summaries=summaries)));raise SystemExit(0)
    assert [x['label'] for x in summaries]==[10,13,20,23,30,33]
    assert sum(x['raw'] for x in summaries)==8388608
    assert sum(x['regular'] for x in summaries)==8
    assert sum(x['inconsistent']+x['feasible'] for x in summaries)==8388600
    assert sum(x['pending'] for x in summaries)==len(pairs)
    for first in {a for a,b in pairs}:
        assert direct_partners(first)=={b for a,b in pairs if a==first}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    cert_path=args.output.with_suffix('.sign-certificates.json')
    cert_path.write_text(json.dumps(certificates,separators=(',',':'))+'\n')
    result=dict(complete=True,raw_assignments=8388608,distinct_nonregular=8388600,
                distinct_regular=2,parity_feasible_first=sum(x['feasible'] for x in summaries),
                nonregular_partners=len(pairs),all_signs='independent integer edge-parity contradiction',
                direct_ordinary_partner_sets='all six match exactly',summaries=summaries,
                certificates_sha256=sha256(cert_path.read_bytes()).hexdigest(),
                raw_sha256=sha256(path.read_bytes()).hexdigest(),
                review_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
