"""Join predictions to outcomes by keys, retain failures and aggregate by geometry.
No existing primary, protocol or holdout file is changed by this program.
"""
import csv,json,sys,math,itertools
from pathlib import Path
from collections import defaultdict
from math import log,sqrt,acos,pi,exp
from decimal import Decimal as D,localcontext
import numpy as np
from scipy.special import beta,betaincinv
from angles import kernel,h
from mps_angles import groups
import geometry as A
import holdout as B

folder=Path('results')
def read(name):
    with open(folder/(name+'.csv'),newline='') as f:
        v=list(csv.DictReader(f))
    assert v and all(None not in r and None not in r.values() for r in v),name
    return v
def save(name,rows):
    rows=list(rows)
    with open(folder/(name+'.csv'),'w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        out.writeheader();out.writerows(rows)
def key(r):return int(r['k']),r['case']
def same(a,b,tol=1.e-10):
    assert math.isclose(float(a),float(b),rel_tol=tol,abs_tol=1.e-15),(a,b)
def lookup(rows,k=key):
    ans={}
    for r in rows:
        assert k(r) not in ans,k(r)
        ans[k(r)]=r
    return ans
def table(name,k=key):return lookup(read(name),k)
def maxabs(arr):return max(abs(x) for x in arr)
def rms(arr):
    v=list(arr);return sqrt(math.fsum(x*x for x in v)/len(v))

def join():
    preds=('walk_pred','spin_pred','mixed_pred')
    result=[];scores=[];P={}
    for fam,outcome,forecast in [('A','polymer','forecasts'),('B','holdout','holdout_forecasts')]:
        data=read(outcome)
        if fam=='B':
            off=lookup(r for r in data if r['weight']=='0.42')
            data=[r for r in data if r['weight']=='0']
        truth=lookup(data);prior=table(forecast)
        assert len(prior)==(42 if fam=='A' else 49)
        assert set(prior)==set(truth)-{(k,'shiftbase') for k in range(2,9)}
        for (k,c),r in prior.items():
            ref=(k,'shiftbase' if c=='crook' else 'full')
            val=float(truth[k,c]['ratio'])
            same(val,float(truth[k,c]['chord'])/float(truth[ref]['chord']))
            w,m=float(r['Rw']),float(r['R1'])
            v=[float(r[j]) for j in preds]
            for a,b in zip(v,[w**.625,m**1.25,m**.75*w**.25]):same(a,b,1.e-13)
            if fam=='B':
                same(r['exploratory'],w**.375*m**.5,1.e-13)
                same(off[k,c]['ratio'],float(off[k,c]['chord'])/float(off[ref]['chord']))
            if c=='full':continue
            P[k,c]=dict(family=fam,k=k,case=c,R0=val,Rw=w,R1=m,**dict(zip(preds,v)),
                        exploratory=r.get('exploratory',''),detuned=off[k,c]['ratio'] if fam=='B' else '',
                        **{j+'_minus_actual':a-val for j,a in zip(preds,v)},D_w=8*log(val)-5*log(w),D_i=8*log(val)-10*log(m),
                        D_mix=8*log(val)-6*log(m)-2*log(w),power0=val**8,powerw=w**5,power1=m**10)
            result.append(P[k,c])
        for k in [*range(2,9),'all']:
            rr=[r for r in result if r['family']==fam and k in (r['k'],'all')]
            for j in preds+(('exploratory','detuned') if fam=='B' else ()):
                err=[float(r[j])-r['R0'] for r in rr]
                scores.append(dict(family=fam,k=k,method=j,count=len(rr),max_abs=maxabs(err),rms=rms(err),
                                   mean_abs=sum(map(abs,err))/len(rr),worst=rr[np.argmax(np.abs(err))]['case'],
                                   max_abs_log=maxabs(log(float(r[j])/r['R0']) for r in rr)))
    assert len(P)==77
    save('comparison',result)
    save('errors',scores)
    I=[]
    for k in range(2,9):
        I.append(dict(k=k,**{j:log(float(P[k,'S'][j]))-2*log(float(P[k,'P'][j])) for j in ('R0',*preds)}))
    save('interaction',I)
    print('signed log interaction at k=8',I[-1])
    print('ratios at k=8, predictions, defects')
    for (k,c),r in P.items():
        if k==8:print(c,*[round(r[j],8) for j in ('R0',*preds,'D_w','D_i','D_mix')],r['detuned'])
    for r in scores:
        if r['k'] in (2,8,'all'):print(*list(r.values())[:4],*[round(r[j]*100,5) for j in ('max_abs','rms','mean_abs')],r['worst'])
    return P

def loops(P):
    extra=[]
    for row in read('loops'):
        k,c=key(row);n=float(row['n'])
        same(row['F'],float(row['chord'])/float(row['vacuum']))
        if c=='full':continue
        x=P[k,c];z=float(row['ratio']);w=x['Rw']**h(n)
        if n==1:same(z,x['R1'],2e-12)
        extra.append(dict(k=k,case=c,n=n,exponent=h(n),ratio=z,pred=w,error=w-z,log_error=log(w/z)))
    assert len(extra)==140
    save('loop_scores',extra)
    for n in (.5,1,1.5,2):
        print('open',n,*[maxabs(r['error'] for r in extra if r['k']==k and r['n']==n) for k in (2,8)])
    def nestkey(r):return (*key(r),float(r['n']))
    measured=table('nesting',nestkey);pred=table('nesting_forecasts',nestkey)
    assert measured.keys()==pred.keys() and len(measured)==120
    out=[]
    for idx,r in measured.items():
        k,c,n=idx;f=pred[idx]
        p=[float(r[f'p{j}']) for j in range(9)]
        same(sum(p),1.,1e-12)
        same(sum(j*x for j,x in enumerate(p)),r['mean'])
        if n==1:same(r['alternating'],f['magnet'])
        a={j:float(r[j]) for j in ('mean_drop','void_ratio','half_ratio')}
        b={j:float(f[j]) for j in ('mean_w','mean_i','void_w','void_i','half_w','half_i')}
        out.append(dict(k=k,case=c,n=n,**a,**b,common=r['common'],common_w=f['common_w']))
    save('nesting_scores',out)
    print('max Ising parity error',maxabs(float(r['alternating'])-float(pred[idx]['magnet']) for idx,r in measured.items() if idx[2]==1))
    print('common count forecasts at n=2')
    for r in out:
        if r['common_w']:print(r['k'],r['common_w'],r['common'])
    for n in (.5,1,1.5,2):
        for k in (3,8,'all'):
            group=[r for r in out if r['n']==n and r['case']!='full' and k in (r['k'],'all')]
            print('nest',n,k,*[round(rms(r[j+'_'+u]-r[z] for r in group),6) for j,z in zip(('mean','void','half'),('mean_drop','void_ratio','half_ratio')) for u in ('w','i')])
    print(next(r for r in out if r['k']==8 and r['case']=='U' and r['n']==2))
    W=table('height_forecasts',lambda r:int(r['k']))
    vs=[]
    for r in read('height'):
        k,cap=int(r['k']),int(r['cap'])
        v=dict(k=k,cap=cap)
        for j in ['var0','var1','fourth0','fourth1','common']:
            val=float(r[j]);w=float(W[k][j]);v[j]=val;v[j+'_walk']=w;v[j+'_rel']=val/w-1.
        for j in ('0','1'):v['excess'+j]=v['fourth'+j]/v['var'+j]**2-3
        vs.append(v)
        if cap==(96 if k<=8 else 128):
            print('height',k,*[round(v[j],7) for j in ('var0','var1','var0_rel','var1_rel','fourth0_rel','fourth1_rel','excess0','excess1','common_rel')])
        if k<=8:
            z=measured[k,'full',2]
            same(v['common'],z['common'],.001); same(r['center'],z['mean'],.001)
    save('height_scores',vs)
    print('continuum modes',8/pi**4*sum(math.tanh(j*pi*sqrt(3)/2)/j**3 for j in range(1,200000,2)),math.tanh(pi*sqrt(3))/(4*pi**2))
def walls():
    groups=defaultdict(list)
    for r in read('wall'):groups[int(r['k'])].append(r)
    out=[]
    for k,rr in groups.items():
        assert [int(r['j']) for r in rr]==list(range(k))
        q=float(rr[-1]['green_after'])/float(rr[0]['green_before'])
        K=lambda col:math.fsum(float(r[col]) for r in rr)
        cost=K('full_cost')
        same(cost,-log(q))
        out.append(dict(k=k,ratio=q,cost=cost,even=K('even_leaf_cost')/cost,odd=K('odd_leaf_cost')/cost))
    print('wall',out[-1])
    save('wall_summary',out)
def tensors():
    def tkey(r):return (*key(r),float(r['n']),int(r['source']),int(r['chi']))
    P={};out=[]
    for name in ['forecasts','extended','odd_forecasts']:
        for kk,r in table(name).items():
            if kk in P:same(P[kk]['Rw'],r['Rw'])
            P[kk]=r
    T={}
    for name in ('pilot','extension','large','high','refine','odd'):
        data=table(name,tkey)
        for idx,r in data.items():
            if idx in T:same(T[idx]['real'],r['real'],1e-10)
            T[idx]=r
    ref={(*key(r),float(r['n'])):r for name in ('polymer','loops') for r in read(name)}
    for (k,c,n,s,chi),r in sorted(T.items()):
        Z=float(r['real'])
        assert Z>0
        if (k,c,n) in ref:
            R=ref[k,c,n]
            if chi>=64:
                e=Z/float(R['chord' if s else 'vacuum'])-1
                if k==8 and c in ('L','full','B'):print('pilot',c,s,chi,e)
        if not s or c=='full' or (k,'full',n,1,chi) not in T:continue
        t=T[k,'full',n,1,chi]
        V=float(t['real']);ratio=Z/V
        vac=both=''
        if (k,c,n,0,chi) in T and (k,'full',n,0,chi) in T:
            vac=float(T[k,'full',n,0,chi]['real'])/float(T[k,c,n,0,chi]['real'])
            both=ratio*vac
        w=P[k,c]
        out.append(dict(k=k,case=c,n=n,chi=chi,raw=ratio,vacuum_factor=vac,normalized=both,
                        exact=ref[k,c,n]['ratio'] if k<=8 else (w['R1'] if n==1 else ''),
                        **{j:w[j] for j in ('walk_pred','spin_pred','mixed_pred')},
                        D_w=8*log(ratio)-5*log(float(w['Rw'])) if not n else '',
                        D_i=8*log(ratio)-10*log(float(w['R1'])) if not n else '',
                        phase=max(abs(float(r['imag'])/Z),abs(float(t['imag'])/V)),
                        drop=max(float(r['max_drop']),float(t['max_drop']))))
    save('mps_summary',out)
    for r in out:
        if r['k']>=12 and (r['case']=='L' or r['k']>=24 and int(r['chi'])>=128):
            print('mps',*[round(float(r[j]),7) if r[j]!='' and j!='case' else r[j] for j in ('k','case','n','chi','raw','normalized','exact','walk_pred','spin_pred','mixed_pred','phase','D_w','D_i')])
    print('worst large phases',max(r['phase'] for r in out if r['k']>8))
def triangle():
    di=table('tri_diagnostics',lambda r:(int(r['m']),float(r['n']),int(r['cap'])))
    T={}
    for name in ('tri_mps_check','tri_mps','tri_mps_large'):
        db=groups(folder/(name+'.csv'))
        assert set(db).isdisjoint(T)
        T.update(db)
    assert set(T)==set(di)
    out=[]
    def val(p):
        u=betaincinv(1/3,1/3,p)
        return (u*(1-u))**(2/3)/(.5+.5*u)**2
    print('continuum quarter to middle',(val(.25)/val(.5))**.625)
    for (m,n,cap),v in sorted(T.items()):
        assert all(z.real>0 or key==('base',m//2) for key,z in v.items())
        c=m//2
        j=round(m*.25-.5)
        K=kernel(m,0)[1,c,:]
        ratio=v['left',j].real/v['left',c].real
        expect=(K[j]/K[c])**h(n)
        same(expect,(val((j+.5)/m)/val(.5))**h(n))
        out.append(dict(**di[m,n,cap],quarter=(j+.5)/m,observed=ratio,theory=expect,rel=ratio/expect-1))
        if not n and cap==max(c0 for mm,nn,c0 in T if mm==m and nn==n):
            print('quarter',m,cap,*[round(float(out[-1][p]),8) for p in ('observed','theory','rel','linear','pole','shape_rms','shape_max')])
    save('tri_summary',out)
def main():
    P=join()
    loops(P)
    walls()
    tensors()
    triangle()
if __name__=='__main__':main()
