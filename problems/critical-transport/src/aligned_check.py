"""New oriented graph fixture with a separate calculation on its full edge list."""
from fractions import Fraction as F
from itertools import combinations
from sensor_check import count
from hashlib import sha256
import sys,csv
def expand(j,q):
    n=9*3**j
    edges=[]
    for u in range(0,n,3):
        for (i,h),z in zip(combinations(range(3),2),(55,70,83)):
            edges.append((u+i,u+h,F(z,100),0))
    # A port of a group is the leaf with repeated base-three digit equal to the port.
    w=3
    while w<n:
        for u in range(0,n,3*w):
            for i,h in combinations(range(3),2):
                edges.append((u+w*i+(w-1)*h//2,u+w*h+(w-1)*i//2,q,1))
        w*=3
    assert len(edges)==(3*n-3)//2
    return n,edges
def main():
    def code(x):
        return sha256(f'{x.numerator:x}/{x.denominator:x}'.encode()).hexdigest()
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('q depth vertices dominant transverse avoidance peak'.split())
    for row in csv.DictReader(open('results/aligned_forecasts.csv')):
        j=int(row['depth']);q=F(row['q'])
        n,edges=expand(j,q)
        a,b=(n-1)//2,n-1
        z,_,_,peak=count(n,edges,a,b,q)
        t=count(n,edges,0,a,q)[0]
        w=n//3
        red=[(i-w,h-w,r,d) for i,h,r,d in edges if min(i,h)>=w]
        r=count(2*w,red,a-w,b-w,q)[0]/z
        assert [code(x) for x in (z,t,r)]==[row[k] for k in ('d_sha','t_sha','a_sha')]
        out.writerow([q,j,n,float(z),float(t),float(r),peak])
        sys.stdout.flush()
if __name__=='__main__':main()
