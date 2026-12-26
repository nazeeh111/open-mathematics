"""Exercise the two order-three solvers on known positive controls at 111.

All 50 ordered tests are generated from the 25 graph templates. Each test
asks for a specified length-37 margin of the second word and accepts either
compatible ordering of its last two totals modulo three. A positive control
is an exact pair of projections. Nothing here assumes it lifts to 333.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
from circle import corr, partner_input
from lift import project
from paley_inputs import inputs

if not __debug__:
    raise SystemExit('Run without -O.')


def totals(a):
    target=446-sum(t*t for t in project(a,3))
    return [(x,y,1-x-y)for x in range(-21,22,2)for y in range(-21,22,2)
            if x%3==1 and x*x+y*y+(1-x-y)**2==target]


def control_input(templates):
    controls=[]
    for row in templates:
        left,right=row[-2:]
        for a,b in ((left,right),(right,left)):
            assert all(sum(w)==1 and len(w)==111 and set(w)<={-3,-1,1,3}for w in (a,b))
            assert all(x+y==668*(s==0)-6 for s,(x,y)in enumerate(zip(corr(a),corr(b))))
            assert all(w[i]==w[10*i%111]for w in (a,b)for i in range(111))
            t=totals(a)
            assert 1<=len(t)<=2 and tuple(project(b,3))in t
            controls.append((a,b,project(b,37),t))
    assert len(controls)==50
    data=b''.join(str(j).encode()+partner_input(a,[y],t)[1:]
                  for j,(a,b,y,t)in enumerate(controls))
    assert sha256(data).hexdigest()=='8767f4e085ee7eb4cb6f5f07598d4a6d3822bb33f539088318ff3345e9ac2207'
    return data,controls


def check(controls,output,alternate):
    records=[]
    hits=[]
    for row in output.splitlines():
        tag,number,*fields=row.split()
        j=int(number)
        assert j==len(records)
        a,b,y,t=controls[j]
        if tag=='pair':
            (digits,)=fields
            assert len(digits)==111 and set(digits)<=set('0123')
            z=[2*int(h)-3 for h in digits]
            assert sum(z)==1 and tuple(project(z,3))in t and project(z,37)==y
            assert all(z[k]==z[10*k%111]for k in range(111))
            assert all(x+w==668*(s==0)-6 for s,(x,w)in enumerate(zip(corr(a),corr(z))))
            hits.append((j,tuple(z)))
        else:
            assert tag=='tested' and len(fields)==10-int(alternate)
            record=list(map(int,fields))
            assert record[-1]==sum(k==j for k,_ in hits)
            assert (j,tuple(b))in hits
            records.append(record)
    assert len(records)==50 and len(set(hits))==len(hits)==100
    return records,sorted(hits)


def compare(controls,output,other):
    first,hits=check(controls,output,False)
    second,hits2=check(controls,other,True)
    assert hits2==hits
    for x,y in zip(first,second):
        assert x[:3]==y[:3] and x[3]<=y[3] and x[4:-2]+x[-1:]==y[4:]
    print('order-three projection controls',len(controls),'returned pairs',len(hits))


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('primary',type=Path)
    parser.add_argument('independent',type=Path)
    args=parser.parse_args()
    data,controls=control_input(inputs(True)[0])
    compare(controls,*(subprocess.check_output([p.resolve()],input=data).decode()
                       for p in (args.primary,args.independent)))
