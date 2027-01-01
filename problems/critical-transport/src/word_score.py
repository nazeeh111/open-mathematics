"""Predeclared forecast scoring. The hit mask, not its complement, identifies an atom."""
from pathlib import Path
import csv,math,sys
from itertools import combinations
from word_layout import sizes,shifts,avoid
def tables(name):
    rows=list(csv.DictReader(open('results/'+name+'.csv')))
    assert len(rows)==3072
    t={(int(x['k']),int(x['shift']),int(x['mask'])):x for x in rows}
    assert len(t)==len(rows)
    return t
def half(p,q):return .5*math.fsum(abs(i-j) for i,j in zip(p,q,strict=True))
def moment(p,s):
    return math.fsum(v for i,v in enumerate(p) if (s&i)==s)
def hitcount(p):return math.fsum(i.bit_count()*x for i,x in enumerate(p))
def covariance(p):
    return [moment(p,a|b)-moment(p,a)*moment(p,b) for a,b in combinations([1<<j for j in range(8)],2)]
def mode(p):return p.index(max(p))
def main():
    A=tables('word_forecasts')
    B=tables('words')
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k shift channel half_l1 max_err neg_count negative_mass mean_hits bias_hits cov_max cov_rms mode_pred mode_true p_top p_true port_half port_true avoid_max'.split())
    for k in sizes:
        def law(j,name='probability'):
            v=[float((B if name=='probability' else A)[k,j,i][name]) for i in range(256)]
            assert abs(math.fsum(v)-1)<2e-12
            return v
        for j in shifts:
            p=law(j);z=hitcount(p);C=covariance(p)
            assert min(p)>=0 and max(abs(w-float(B[k,j,i]['avoid'])) for i,w in enumerate(avoid(p)))<1.e-12
            for name in ('walk','magnet','joint','independent'):
                v=law(j,name)
                d=[a-b for a,b in zip(covariance(v),C,strict=True)]
                out.writerow([k,j,name,half(v,p),max(abs(a-b) for a,b in zip(v,p)),sum(a<-1e-10 for a in v),sum(-a for a in v if a<0),
                    z,hitcount(v)-z,max(map(abs,d)),math.sqrt(math.fsum(a*a for a in d)/len(d)),mode(v),mode(p),
                    max(v),max(p),half(v,law(0,name)),half(p,law(0)),max(abs(a-b) for a,b in zip(avoid(v),avoid(p)))])
if __name__=='__main__':main()
