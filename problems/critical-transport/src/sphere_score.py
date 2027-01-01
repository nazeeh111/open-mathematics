"""Compare all finite roots and check the ordering using the independent brackets."""
import csv,math,sys
from collections import defaultdict
from sphere_certify import key
def rows():
    data={key(r):r for r in csv.DictReader(open('results/sphere.csv'))}
    cert={key(r):r for r in csv.DictReader(open('results/sphere_certificate.csv'))}
    assert len(cert)==len(data)==276
    for k,row in cert.items():
        d,L,m,a,b=k
        if m=='B':
            B,C,A=[cert[d,L,j,a,b] for j in 'BCA']
            assert int(B['z_upper'])<int(C['z_lower'])<int(C['z_upper'])<int(A['z_lower'])
    for r in csv.DictReader(open('results/sphere_forecasts.csv')):
        k=key(r);v=data[k]
        z=float(v['z'])
        if k[4]:assert abs(1/z-float(v['scaled_mean']))<1e-12
        yield {**r,'z':z,'mean':v['scaled_mean'],'leading_rel':1-float(r['leading'])/z,
            'error':z-float(r['forecast']),'relative':1-float(r['forecast'])/z}
def main():
    R=list(rows())
    o=csv.DictWriter(sys.stdout,fieldnames=list(R[0]),lineterminator='\n')
    o.writeheader();o.writerows(R)
    for d in (3,4,5):
        group=[r for r in R if int(r['d'])==d]
        Lmax=max(int(r['L']) for r in group)
        for m in ('A','B','C'):
            print('case',d,m,file=sys.stderr)
            for r in group:
                if r['rule']==m and r['a']=='0' and r['b']=='1':
                    print(r['L'],*[round(float(r[j]),8) for j in ('W','H','leading','forecast','z','error','relative')],file=sys.stderr)
        for size in ('all',Lmax):
            p=[r for r in group if size=='all' or int(r['L'])==size]
            print('worst rel',d,size,*[max(float(r[j]) for r in p) for j in ('leading_rel','relative')],file=sys.stderr)
if __name__=='__main__':main()
