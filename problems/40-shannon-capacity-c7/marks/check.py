#!/usr/bin/env python3
"""Offline check of the marked seven-cycle bounds and finite comparisons."""
from hashlib import sha256
import json

from raw import STANDARD,DEN,check
from program import inputs,prepare,lists,HERE
from grid import enclose
from weights import audit,entropy,G
from backwards import recheck,alternative_inputs
from groups import panels,normal,synth

UNIT=10**35
TRIAL=STANDARD+235*10**18
FINAL=325884941026*10**19
PROFILE=['d1ea1ab5914aa61b0fc989fcc05cf4864a6696189ab82652641b5e33fa60778a',
         '4291649a8ed2690d08e3253f4afc7e3e9b5c6f3ccc233b8cb1071479a9758d72']


def stamp(local,plain,joint):
    rows=[('plain',i,(),k,c) for i,a in enumerate(plain) for k,c in a.items()]
    for label,groups in (('marked',enumerate(local)),('list',joint.items())):
        rows.extend((label,i,t,k,c) for i,x in groups for t,y in x.items() for k,c in y.items())
    return sha256(json.dumps(sorted(rows)).encode()).hexdigest()


def stage(scheme,out,rate,old=False):
    """Use two different calculations of the mean anchor demand."""
    c,h,local,pairs=out
    minima,result=audit(scheme,*out,strict=old)
    if old:
        check(minima==(70671277190526544,257500136913438321,7249967),
              'published margins')
    score,positive,charges=entropy(scheme,c,result)
    floor,box,unit=recheck(scheme,out)
    check(abs(floor-score)<=10,'two cost calculations')
    uses,z,demand,common,u,d,e=result
    check(sum(n*max(1,len(w)) for n,y,den,w in uses)==scheme['denominator'],'frequencies')
    check(len(pairs)==60 and len(h)==29 and sum(map(len,local))==413,'table sizes')
    check(sum(demand[1:])*G<4*common*scheme['denominator']*(G-c[()]),'anchor ratio')
    for k,(lo,hi) in box.items():
        delta=common*scheme['denominator']
        check(lo*delta<=demand[k]*unit<=hi*delta,'demand for '+str(k))
    check(len(box)==9 and min(score,floor)>10**5,'insufficient gain for finite estimates')
    check(len(uses)<1000 and max(len(row) for row in local)<1000
          and len(scheme['right'])<1000 and max(len(x) for x in h.values())<1000,
          'size of each choice')
    print('PASS at',str(rate)[0]+'.'+str(rate)[1:],'margin',score,'reverse',floor,
          'target',sum(positive),'reserve',sum(charges),flush=True)
    return dict(numerator=str(rate),margin=score,reverse=floor,target=sum(positive),
                reserve=sum(charges),minima=minima)


def compare(to,previous):
    records=json.loads((HERE/'comparisons.json').read_bytes())
    check(len(records)==18,'pinned 700-letter data')
    for name,obj in records.items():
        d=int(obj['dimension'])
        m=int(obj['M'])
        check(d==700 and m>0 and previous**d>m*DEN**d,'outside rate '+name)
    check(3*DEN<previous<to<4*DEN and 100*3**99*(to-previous)>DEN,'floor comparison')
    upper=3317667207394095392733208298072381372
    r=10**36
    def test(x):return x**3+7*r*x**2-49*r*r*x+49*r**3
    check(test(upper-1)<0<test(upper),'Lovasz bracket')
    print('PASS 18 comparisons, strict witness comparison, ceiling numerator',upper,
          'width in units 10^-36',upper-to*10**6,flush=True)


def group_scores(doc,local,plain,frames,joint):
    """Take a certified lower bound for each summand of the combined test."""
    factory=panels(doc['auxiliary'],frames)
    up=synth(doc,frames,local,plain,joint,FINAL,prep=factory)
    score,targets,anchor,low,high,records=up
    tables={}
    rows=[]
    for branch in (0,1):
        for s,k in records['pairs']:
            batch=factory(k,normal(k,s[0],branch))
            n,poly=batch
            tables[branch,s,k]=batch
            for count,data in poly.items():
                for d,c in data.items():
                    rows.append((branch,*s,k,n,count,d,c))
    sig=sha256(json.dumps(sorted(rows)).encode()).hexdigest()
    check(sig=='9542a26c86c3d9b70d26c11449c3db20f8661d6dc31e1b07c68bb7bef32a9e24',
          'secondary lists')
    scheme=doc['scheme']
    wt,rounded=alternative_inputs(scheme,local,plain,joint,tables,FINAL)
    check(wt[0]=={**records['anchor'],():records['u']} and wt[1]==records['H']
          and wt[2]==records['L'] and rounded==records['bundles'],'rounded inputs')
    replayed,cost,u=recheck(scheme,wt,rounded)
    for k in range(1,10):
        a,b=cost[k]
        check(a*10**90<=u*high[k-1] and b*10**90>=u*low[k-1],'interval mismatch')
    check((score,targets,anchor)==(5629086702911696807545965,
          50253264297796087237891694001,-50247635211093175541084148036),'final margins')
    check(replayed==score and score>10**5,'second demand check')
    print('PASS at 3.25884941026, margin',score,'reverse',replayed,flush=True)
    print('two sets of',len(records['pairs']),'group choices',sig,flush=True)


def run():
    if not __debug__:raise RuntimeError('assertions must be enabled')
    doc=inputs()
    local,plain,frames=prepare(doc)
    scheme=doc['scheme']
    for updated,rate in ((False,STANDARD),(True,TRIAL)):
        j=lists(doc,frames,updated)
        check(stamp(local,plain,j)==PROFILE[updated],"layer digests")
        out=enclose(scheme,local,plain,j,rate,DEN)
        checked=stage(scheme,out,rate,not updated)
        check(checked['margin']==(245066130380883738188254412 if updated else 8583334),
              'expected margin')
    group_scores(doc,local,plain,frames,j)
    check(STANDARD<TRIAL<FINAL and FINAL==3258849410260000000000000000000,'rate order')
    compare(FINAL,STANDARD)


if __name__=='__main__':
    run()
