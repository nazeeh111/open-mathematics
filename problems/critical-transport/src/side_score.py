"""Compare joint visit-and-side weights, marginal side events and conditional Pearson correlations."""
from pathlib import Path
from itertools import product
from word_layout import avoid
from side_layout import shifts,sizes,targets
import csv,math,sys
from math import fsum
def tables(file):
    a=list(csv.DictReader(open('results/'+file+'.csv')))
    b={(int(r['k']),int(r['shift']),r['pair'],int(r['mask'])):r for r in a}
    assert len(a)==len(b)==6912
    return b
def vector(a,name):
    return [[float(r[name+str(i)]) for r in a] for i in range(4)]
def correlation(p,q,b):
    d=p*q*(1-p)*(1-q)
    return (b-p*q)/math.sqrt(d) if d>0 else None
def distance(a,b):return fsum(abs(x-y) for v,w in zip(a,b,strict=True) for x,y in zip(v,w,strict=True))*.5
def main(mode):
    A=tables('side_forecasts');B=tables('sides');assert set(A)==set(B)
    out=csv.writer(sys.stdout,lineterminator='\n')
    assert mode in ['summary','conditions','laws']
    headers={
     'summary':'joint_half separate_half dependence_half side_half max_error neg_count negative_mass min_weight separate_negatives max_atom_error rho_pred rho_true rho_max rho_mean reversal_pred reversal_true',
     'conditions':'deleted avoid_pred avoid_true rho_pred rho_true abs_error p q both',
     'laws':'outcome prediction polymer independent',
    }
    out.writerow(('k shift pair '+headers[mode]).split())
    R=range(256)
    for k in sizes[1:]:
        for s,_,_ in targets(k):
            predicted=[]
            for j in shifts:
                arg=[k,j,s]
                a=[A[k,j,s,m] for m in R];b=[B[k,j,s,m] for m in R]
                u=vector(a,'joint');v=vector(a,'separate');w=vector(b,'hit')
                assert all(abs(fsum(map(fsum,q))-1)<1e-10 for q in (u,v,w))
                assert min(map(min,w))>=0
                T=list(map(fsum,w));H=list(map(fsum,u));C=list(map(fsum,v))
                words=[fsum(row[i] for row in w) for i in R]
                benchmark=[[x*r for x in words] for r in T]
                conditional=[avoid(row) for row in w]
                check=[avoid(row) for row in u]
                err=[];rhos=[]
                for m in R:
                    z=fsum(r[m] for r in conditional)
                    assert z>0
                    x0,x1,x2,both=[r[m]/z for r in conditional]
                    p,q=x1+both,x2+both
                    actual=correlation(p,q,both)
                    assert actual is not None and abs(actual)<=1+1e-12
                    rho=float(a[m]['rho'])
                    zpred=float(a[m]['avoid'])
                    assert abs(fsum(r[m] for r in check)-zpred)<1e-12
                    assert abs(check[3][m]/zpred-float(a[m]['both']))<1e-10
                    if mode=='conditions':out.writerow(arg+[m,zpred,z,rho,actual,abs(rho-actual),p,q,both])
                    err.append(abs(rho-actual));rhos.append(actual)
                if mode=='laws':
                    for t in range(4):out.writerow(arg+[t,H[t],T[t],C[t]])
                if mode=='summary':
                    err4=[abs(x-y) for x,y in zip(T,H)]
                    neg=[-r for row in u for r in row if r<0]
                    out.writerow(arg+[distance(u,w),distance(v,w),distance(benchmark,w),.5*fsum(err4),max(err4),
                            len(neg),fsum(neg),min(map(min,u)),sum(x<0 for t in v for x in t),
                            max(abs(x-y) for r,t in zip(u,w) for x,y in zip(r,t)),
                            a[0]['rho'],rhos[0],max(err),fsum(err)/256,H[1],T[1]])
                predicted.append([t['rho'] for t in a])
            assert predicted[0]==predicted[1]==predicted[2]
if __name__=='__main__':main('summary' if len(sys.argv)<2 else sys.argv[1])
