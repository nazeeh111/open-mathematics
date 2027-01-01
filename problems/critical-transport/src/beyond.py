"""Independent simplex walk solves, bottleneck test, irreversible flow, Gaussian static and dynamic response."""
import numpy as np
import math,csv,sys
from scipy.sparse import eye,coo_matrix
from scipy.sparse.linalg import spsolve
from aligned_check import expand

def walk_simplex():
    rows=[]
    for j in range(6):
        N,edges=expand(j,1)
        def response(size):
            i,l=zip(*[(i,k) for i,k,_,_ in edges if max(i,k)<size])
            A=coo_matrix((np.ones(len(i)),(i,l)),shape=(size,size)).tocsc()
            b=np.zeros(size);b[0]=1
            return spsolve(3*eye(size,format='csc')-A-A.T,b)[(N-1)//2]
        n=j+1;R=((5/3)**n-1)/2
        pred=(5*R+4)/(12*R+8)
        val=response(2*N//3)/response(N)
        assert abs(val-pred)<5e-11
        rows.append(('simplex',j+2,N,val,pred))
    return rows
def crossover():
    out=[]
    for k in range(2,11):
        e=10.**(-k)
        u=0.
        j=0
        while u<.25:
            t=1-u
            u+=t*((2-u)*u*u+e*t**3)/(1+(1+e)*t**3)
            j+=1
        out.append(('crossover',e,j,j*math.sqrt(e),math.pi/math.sqrt(2)))
    return out
def branching():
    out=[]
    for b in (2,3,6):
        p=m=1.
        for j in range(1,100001):
            p=-math.expm1(b*math.log1p(-p/b))
            m=math.tanh(b*math.atanh(m/b))
            if j in (100,1000,10000,100000):
                out.extend([('survival',b,j,p*j,2*b/(b-1)),
                            ('tree_spin',b,j,m*math.sqrt(j),math.sqrt(3*b*b/(2*(b*b-1))))])
    return out
def gaussian():
    out=[]
    for d in (3,5):
        for L in (4,8,16,32,64,128):
            p=1.5
            a=(L**-2)+d*(2-2*math.cos(p/L))
            static=1/(L*L*a)
            target=1/(1+d*p*p)
            assert abs(static-target)<=d*p**4/(12*L**2)
            out.extend([('massive_free',d,L,static,target),('relaxation',d,L,math.exp(-L*L*a),math.exp(-1/target))])
    return out
if __name__=='__main__':
    csv.writer(sys.stdout,lineterminator='\n').writerows([['system','parameter','size_or_steps','value','reference'],*walk_simplex(),*crossover(),*branching(),*gaussian()])
