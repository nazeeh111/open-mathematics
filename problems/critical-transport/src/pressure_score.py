"""A complex seam orientation turned into a nesting generating function.
All outputs are diagnostics for the given cap. No negative terms are dropped.
"""
import csv,sys,cmath,math,json
from pathlib import Path
from pressure_predict import pressure,rate,fourth,infer
from nesting_predict import geometry,center,magnet
from functools import lru_cache

def measure(r):
    k,n,cap=r['k'],r['n'],r['cap']
    raw={s:complex(x,y) for s,x,y in r['sectors']}
    theta=math.acos(n/2)
    vac=sum(raw.values())
    assert vac.real>0
    C={s:x*cmath.exp(1j*theta*s)/vac for s,x in raw.items()}
    K=max(map(abs,C))
    pair=[(C.get(j,0)+C.get(-j,0) if j else C[j]) for j in range(K+1)]
    poly=[[1.],[0.,n/2]]
    for j in range(2,K+1):
        base=[0.]+[n*z for z in poly[-1]]
        for i,z in enumerate(poly[-2]):base[i]-=z
        poly.append(base)
    P=[sum(pair[j]*poly[j][i] for j in range(i,K+1)) for i in range(K+1)]
    def G(u):return sum(v*(u**j) for j,v in enumerate(P))
    def raw_moment(q):return sum(v*(j**q) for j,v in enumerate(P))
    a=raw_moment(1)
    b=3*(raw_moment(2)-a*a)-2*a
    S=[G(math.cosh(s)) for s in (1,2,3)]
    assert min(z.real for z in S)>0
    return dict(k=k,n=n,cap=cap,variance=a.real,cumulant4=b.real,
        **{f's{j+1}':math.log(z.real) for j,z in enumerate(S)},
        max_imag=max(abs(v.imag) for v in [a,b,*S,*P]),
        max_sector_imag=max(abs(v.imag) for v in C.values()),min_mass=min(v.real for v in P),
        norm_error=abs(G(1)-1),even_odd=G(-1).real,logZ=r['log_base']+math.log(vac.real),
        prob=[v.real for v in P])
def score(folder='results',partial=False):
    folder=Path(folder)
    small={(int(r['k']),float(r['n'])):r for r in csv.DictReader(open(folder/'nesting.csv')) if r['case']=='full'}
    height={(int(r['k']),int(r['cap'])):r for r in csv.DictReader(open(folder/'height.csv'))}
    @lru_cache(None)
    def plus(k):return magnet(geometry(k,'full'),center(k))
    allrows={}
    for line in open(folder/'pressure.jsonl'):
        v=measure(json.loads(line))
        k,n,c=v['k'],v['n'],v['cap']
        assert (k,n,c) not in allrows
        P=v.pop('prob')
        v.update(small_dist='',small_vacuum='',ising_diff='',height_diff='')
        if (k,n) in small:
            R=small[k,n]
            assert len(P)<=9
            v['small_dist']=max(abs(a-float(R[f'p{j}'])) for j,a in enumerate(P+[0.]*(9-len(P))))
            v['small_vacuum']=abs(v['logZ']-math.log(float(R['vacuum'])))
        if n==1 and not partial:v['ising_diff']=v['even_odd']-plus(k)
        if n==2 and (k,c) in height:v['height_diff']=v['variance']-float(height[k,c]['center'])
        allrows[k,n,c]=v
    if not partial:
        assert len(allrows)==64,len(allrows)
        with open(folder/'pressure_values.csv','w') as f:
            out=csv.DictWriter(f,list(next(iter(allrows.values()))),lineterminator='\n')
            out.writeheader();out.writerows(allrows.values())
    scores=[]
    for (k,n,c),v in allrows.items():
        if (k//2,n,c) not in allrows or k%2:continue
        old=allrows[k//2,n,c]
        d={j:(v[j]-old[j])/math.log(2) for j in ('variance','cumulant4','s1','s2','s3')}
        nn=infer(d['variance'])
        scores.append(dict(k=k,n=n,cap=c,**d,target_v=rate(n),target_c=fourth(n),
            **{f'target_s{j}':pressure(n,j) for j in (1,2,3)},
            n_from_variance=nn,kappa_from_variance=(4/(1+math.acos(nn/2)/math.pi) if nn else ''),
            **{f'implied_s{j}':(pressure(nn,j) if nn else '') for j in (1,2,3)}))
    if scores and not partial:
        with open(folder/'pressure_doublings.csv','w') as f:
            out=csv.DictWriter(f,list(scores[0]),lineterminator='\n')
            out.writeheader();out.writerows(scores)
    for j in ('max_imag','max_sector_imag','min_mass','norm_error','small_dist','small_vacuum','ising_diff','height_diff'):
        D=[v[j] for v in allrows.values() if v[j]!='']
        if D:print(j, (min if j=='min_mass' else max)(D,key=(None if j=='min_mass' else abs)))
    for v in scores:
        if v['cap']==max(r['cap'] for r in scores if r['k']==v['k'] and r['n']==v['n']):
            print(v['k'],v['n'],v['cap'],*[round(v[j],8) for j in ('variance','cumulant4','s1','s2','s3')])
if __name__=='__main__':score(partial='--partial' in sys.argv)
