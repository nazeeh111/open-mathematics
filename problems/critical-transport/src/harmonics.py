"""Evaluate four equal-height angle lists encoded by exact row heights /64."""
from fractions import Fraction as F
from math import asin,sqrt,degrees
import sys,csv
from arch_poly import fmt
from angle_mass import calculate

def stacks(n):
    assert n>0 and n%2==0
    for j in (0,2,3,4):yield j,[68-j,68+j]*(n//2)
def main():
    if not __debug__:raise RuntimeError('assertions required')
    w=csv.writer(sys.stdout,lineterminator='\n')
    if '--direct' in sys.argv:
        from angle_direct import solve
        w.writerow(['rows','j','moment','crossing','flux_residual'])
        for n in (2,4,6):
            for j,L in stacks(n):
                a=tuple(degrees(asin(t*sqrt(3)/128)) for t in L)
                m,z,e=solve(a)
                assert e<2e-11
                w.writerow([n,j,m,z,e]);sys.stdout.flush()
        return
    w.writerow(['rows','j','bits','m_lo','m_hi','B_lo','B_hi'])
    for n in list(map(int,sys.argv[1:])) or [2,4,6,16,32,64]:
        for j,L in stacks(n):
            q=26*n+496
            m,z=calculate(L,q,heights64=True)
            assert 0<z[0]<z[1]<1 and 0<m[0]<m[1]
            assert max(z[1]-z[0],m[1]-m[0])<F(1,10**62)
            w.writerow([n,j,q,*[fmt(v,i,60) for a in (m,z) for i,v in enumerate(a)]])
            print('completed',n,j,q,file=sys.stderr,flush=True)
            sys.stdout.flush()
if __name__=='__main__':main()
