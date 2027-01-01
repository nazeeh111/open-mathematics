"""First correction suggested by a known difference at finite depth.
Every proposed correction is checked by independent deterministic ODE integration.
This file concerns a post-outcome calculation."""
from scipy.integrate import solve_ivp
import csv,sys,math
B=8/5
def coefficients(u,v):
    # Integrate in t=r^4. The 1/sqrt(Y) term then has a removable limit at the start.
    def rhs(r,state):
        y,d=state
        if not r:return [0.,0.]
        y=max(0,y)
        slope=0 if not y else d/y**.5
        return [16*r**3*(B+2*u*y**.5-v*y),16*r**3*(.025*y**(-.25)+u*slope-v*d) if y else 0.]
    # Seed the first short interval with its leading analytic expansion.
    T=1e-3
    y=4*B*T**4
    d=16*.025*(4*B)**(-.25)*T**3/3
    sol=solve_ivp(rhs,[T,1.],[y,d],method='DOP853',rtol=1e-11,atol=1e-15)
    assert sol.success
    y,d=sol.y[:,-1]
    answer=.25*y**(-1.25)*d
    # Independent reciprocal-time integral in the Y coordinate.
    from scipy.integrate import quad
    V=lambda z:4*(B+2*u*math.sqrt(z)-v*z)
    alt=.25*y**(-1.25)*V(y)*quad(lambda a:16*.025*y**.75*a*a/(V(y*a**4)**2),0.,1.,epsabs=1e-13,epsrel=1e-12)[0]
    assert abs(answer-alt)<2.e-10
    if u==v==0:assert abs(answer-.025/(3*B*math.sqrt(4*B)))<2e-11
    return answer
def main():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('u4 v coefficient N measured relative_difference'.split())
    data={(int(r['N']),int(r['arity']),int(r['u4']),int(r['v'])):(int(r['scaled_lo'])+int(r['scaled_hi']))/(2*int(r['den'])) for r in csv.DictReader(open('results/flow_scores.csv'))}
    for u in [-1,0,1]:
        for v in [-1,0,1]:
            c=coefficients(u/4,v)
            for n in (256,4096,65536,1048576):
                f=n**.25*(data[n,3,u,v]-data[n,6,u,v])
                out.writerow([u,v,c,n,f,f/c-1])
if __name__=='__main__':main()
