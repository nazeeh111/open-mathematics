"""Independent standard-library check of the eight-probe experiment.

No import of any experiment module. Sum disjoint events directly and compute
the sharp largest event error, including a subset that attains it.
"""
import csv
from fractions import Fraction as F
from itertools import product
from math import fsum,prod,isclose
from pathlib import Path
R=Path('results')
def tab(name):
    with (R/(name+'.csv')).open() as f:
        return list(csv.DictReader(f))
def group(rows,*cols):
    a={tuple(x[c] for c in cols):x for x in rows}
    assert len(a)==len(rows)
    return a
def near(a,b,tol=4.e-12):
    assert isclose(float(a),float(b),rel_tol=tol,abs_tol=tol),(a,b)
def candidates(rows,name):
    lo=[int(x[name+'_lo']) for x in rows]
    return [i for i,x in enumerate(rows) if int(x[name+'_hi'])>=max(lo)]
def bounds():
    rows=tab('word_positive')
    assert [(int(r['k']),int(r['mask']),int(r['den'])) for r in rows]==[(8,i,10**20) for i in range(256)]
    for c in ('joint','direct','inverted'):
        assert candidates(rows,c)==[42,84]
    for c in ('direct','inverted'):
        l=h=0
        for x in rows:
            u,v,a,b=[int(x[y]) for y in ('joint_lo','joint_hi',c+'_lo',c+'_hi')]
            assert 0<u<=v and 0<a<=b
            l+=max(0,a-v,u-b);h+=max(abs(a-v),abs(u-b))
        lo,hi=F(l,2*10**20),F(h,2*10**20)
        assert F('0.0047979')<lo<hi<F('0.0047985')
        print(f'k=8 center, {c} bounds  {float(lo):.12f} .. {float(hi):.12f}  (rounded)')
    signed=group(tab('word_certificate'),'shift','channel','mask')
    assert len(signed)==2304
    for j,expected in zip(['-1','0','1'],[9,17,10]):
        for c in ('walk','magnet','joint'):
            neg=0
            for i in range(256):
                r=signed[j,c,str(i)]
                l,h=int(r['lower']),int(r['upper'])
                assert l<=h and (h<0 or l>0)
                neg+=h<0
            assert neg==(expected if c=='walk' else 0)
    print('k=2 walk-only negative weights verified for all three endpoints (9, 17, 10)')
def main():
    if not __debug__:raise RuntimeError('Verification requires assertions. Run without -O.')
    cases=list(product(['2','4','6','8'],['-1','0','1']))
    bits=range(256)
    a,b=[group(tab(file),'k','shift','mask') for file in ('word_forecasts','words')]
    score=group(tab('word_scores'),'k','shift','channel')
    assert len(a)==len(b)==3072 and len(score)==48
    disjoint=[[x for x in bits if not x&y] for y in bits]
    for k,j in cases:
        A=[a[k,j,str(i)] for i in bits];B=[b[k,j,str(i)] for i in bits]
        total=fsum(float(x['mass']) for x in B)
        p=[float(x['mass'])/total for x in B]
        assert min(p)>=0
        q=[(float(x['I'])/float(A[0]['I']))**.75*(float(x['W'])/float(A[0]['W']))**.25 for x in A]
        for i in bits:
            near(p[i],B[i]['probability'])
            near(fsum(p[x] for x in disjoint[i]),B[i]['avoid'])
            near(q[i],A[i]['avoid_joint'])
            near(prod(1-q[1<<r] if i>>r&1 else q[1<<r] for r in range(8)),A[i]['independent'])
        for channel in ['walk','magnet','joint','independent']:
            pr=[float(x[channel]) for x in A];near(fsum(pr),1.)
            if channel!='independent':
                for i in bits:
                    near(fsum(pr[x] for x in disjoint[i]),A[i]['avoid_'+channel])
            d=[x-y for x,y in zip(pr,p)]
            tv=fsum(map(abs,d))*.5
            excess=[i for i in bits if d[i]>0]
            near(fsum(pr[i] for i in excess)-fsum(p[i] for i in excess),tv)
            s=score[k,j,channel];near(tv,s['half_l1']);near(max(map(abs,d)),s['max_err'])
            if (k,j)==('8','0'):
                print(f'{channel:>12s}   half L1 {tv:.10f}   attaining event has {len(excess)} words')
                if channel=='joint':
                    assert min(pr)>0 and tv<.00480
                    for i,r in enumerate(tab('word_positive')):
                        for x,c in ((pr[i],'joint'),(p[i],'direct')):
                            assert float(r[c+'_lo'])/1e20-1e-15<=x<=float(r[c+'_hi'])/1e20+1e-15
                        h=int(f'{i:08b}'[::-1],2)
                        near(p[i],p[h]);near(pr[i],pr[h])
                    print(f'   tied words 42 and 84   forecast {pr[42]:.10f}   count {p[42]:.10f}')
    bounds()
    print('Checked all 3,072 visit patterns and 48 comparisons')
if __name__=='__main__':main()
