"""The interior-only winding functional and its pole test in the manuscript.
Exhaustive prefix verification is independent of the boundary contractions."""
from moments import table
from projection import lattice
from angles import read
import numpy as np
import cmath,math,csv,sys

def edge_sums(graph,s,tests):
    g,z,mark,t,theta=graph
    eta=1j*t[s]; x=1/math.sqrt(2+math.sqrt(2))
    total=np.zeros(tests.shape[1],complex)
    def walk(blocked,last,cur,heading,turn,w):
        for v in g[cur]:
            if v==last:continue
            h=z[v]-z[cur]
            a=turn+cmath.phase(h/heading)
            total[:]+=eta*abs(h)/h*w*cmath.exp(1j*11/8*a)*(tests[v]-tests[cur])
            if not (blocked>>v)&1: walk(blocked|(1<<v),cur,v,h,a,w*x)
    i=int(mark[s]);walk(1<<i,-1,i,eta,0.,x)
    return total
def run():
    data=read()
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['m','n','source','target','mass','power1','power2','power3','pole','port_per_pitch','predicted_by_regular_part'])
    for m in range(3,18):
        graph=lattice('tri',m)
        g,z,mark,t,theta=graph
        s=m//2;b=m+(m-1)//2
        corners=z[mark]-1j*math.sqrt(3)*t/6
        a0=z[mark[s]];b0=z[mark[b]]
        zz=z-a0
        pitch=1.
        pole=np.zeros(len(g),complex)
        ix=z!=b0
        pole[ix]=t[b]/(z[ix]-b0)
        pole[~ix]=-1j*math.pi/pitch
        pole-=t[b]/(a0-b0)
        P=np.column_stack((zz,zz*(zz/m),zz*(zz/m)**2,pole))
        assert max(abs(P[mark[s]]))<1e-14
        turns=theta-theta[s]-math.pi+2*math.pi*(np.arange(len(mark))<s)
        for n in (0.,.5,1.,1.5,2.):
            if (m,n) not in data:continue
            X=table(m,{(m,0):data[m,n]})[s]
            omega=np.exp(1j*(1-(1+3*math.acos(n/2)/math.pi)/4)*turns)
            val=(omega*X)@P[mark]
            if m<=5 and n==0:
                direct=edge_sums(graph,s,P)
                assert max(abs(direct-val))<1e-11,(m,direct,val)
            M=X@abs(corners-corners[s])
            resid=(val[3]/omega[b]).imag/M
            measured=X[b]/(M*pitch)
            out.writerow([m,n,s,b,M,*abs(val[:3]/M),resid*m*m,measured*m*m,(measured+resid/math.pi)*m*m])
if __name__=='__main__':run()
