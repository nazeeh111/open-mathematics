"""Numerical checks by direct integration, independent of the analytic sign arguments.
Run with NumPy and SciPy. No computation in this file is used as proof.
"""
from math import exp, log, factorial, comb, pi, lgamma
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import gammainc, gammaln, hyp1f1
from scipy.stats import gamma


def close(x,y,tol=5e-9):
    if abs(x-y) > tol*(1+abs(x)+abs(y)):
        raise ArithmeticError((x,y))


def plateau(d, b, R=float("inf")):
    """Integrate the unnormalized radius density and its moments."""
    def integral(j,k):
        init = b**(d+j)/(d+j) if not k else 0.
        return init+quad(lambda r:r**(d-1+j)*(r-b)**k*exp(b-r),b,R,
                         epsabs=1e-11,epsrel=1e-12)[0]
    z = integral(0,0)
    m = integral(0,1)/z
    v = integral(0,2)/z-m*m
    M = integral(2,0)/z
    excess = log(d*z)+m-d/2*log((d+2)*M/d)
    return excess,m,v,M,z


def endpoint_checks():
    for d in (1,2,3,5,8,12):
        for multiple in (0,.25,.75,1.5,4,8):
            b = d*multiple
            A = lambda j:sum(comb(j,k)*b**(j-k)*factorial(k) for k in range(j+1))
            h = 1-b*A(d-1)/A(d)
            L,m,_,_,_ = plateau(d,b)
            close(m,d*h)
            close(L,log(A(d))+m-d/2*log(A(d+2)/A(d)))
            if L<=0:
                raise ArithmeticError(("infinite endpoint",d,b,L))
            if b>0:
                db = 1e-4
                numeric = (plateau(d,b+db)[0]-plateau(d,b-db)[0])/(2*db)
                formula = d*b**d/(2*A(d))*(2*h-1+b*b*A(d)/A(d+2))
                close(numeric,formula,2e-7)

        b = .8*d
        def derivative(R):
            _,m,v,M,z = plateau(d,b,R)
            return 1+R-b-m-d/2*(R**2/M-1)
        R = brentq(derivative,b+.01,8*d+10)
        _,m,v,M,z = plateau(d,b,R)
        x = R-b-m
        P = b**d/(d*z)
        p = R**(d-1)*exp(b-R)/z
        close(m,d-R*p-b*(1-P))
        close(v,d-R*p*(1+x)-b*P*m)
        numerical = R*(derivative(R+.00005)-derivative(R-.00005))/.0001
        formula = -1+(1+x)*(1-2*v/d)+b*P*(1-2*m*(1+x)/d)
        close(numerical,formula,2e-7)
        # Dropping the log-normalizer variation would give -1 at the root.
        close(derivative(R)-1,-1)
        print(f"d={d:2d} b={b:6.2f} stationary R={R:10.6f} R H''/p={formula:11.6f}")


def growth_checks():
    for d in (2,3,6,15,50,100):
        n = d+2
        alpha = 2/n
        def exponent(t):
            if t<.8*n:
                return -alpha*log(hyp1f1(n,n+1,-t))
            return alpha*(n*log(t)-gammaln(n+1)-log(gammainc(n,t)))
        from math import expm1
        psi = lambda t:expm1(exponent(t))*exp(-t)
        # Both integrals are truncated, numerical tails beyond 100 are negligible here.
        L = sum(quad(lambda t:psi(t)/t,a,b,epsabs=1e-13)[0]
                for a,b in [(0,1),(1,10),(10,100)])
        upper = log((n+1)/(n-1))-1/(n**3+2)
        law = 1+quad(psi,0,100,epsabs=1e-13)[0]
        if not (0<L<upper<alpha and log(law)<L):
            raise ArithmeticError((L,upper,alpha,law))
        print(f"d={d:3d} n³(2/n-L)={n**3*(alpha-L):10.6f} "
              f"n² transfer cost={n*n*(1-log(law)/alpha):10.6f}")


def radial_columns(d,k,p):
    """Population test for d by d-k arrays mixing two dependent-coordinate laws.

    The uniform isotropic ball and the isotropic exponential radius have
    the same direction distribution as the Gaussian. The angular volume
    cancels in the moment ratio, even for large admissible negative p.
    """
    b = (d-k)//3
    a = d-k-b
    gaussian = p/2*log(2)+lgamma((d+p)/2)-lgamma(d/2)
    ball = p/2*log(d+2)-log(1+p/d)
    exponential = lgamma(d+p)-lgamma(d)-p/2*log(d+1)
    exact = b*(ball-gaussian)+a*(exponential-gaussian)
    kb = 4/(d+4)
    ke = (4*d+6)/(d+1)
    predicted = p*(p-2)/8/d*(b*(kb-2)+a*(ke-2))
    return exact,predicted


def determinant_checks():
    for k,p in [(0,-.9),(0,1),(0,2),(0,4),(2,-2),(4,-4.8)]:
        errors = []
        for d in (24,96,384,1536,6144):
            exact,predicted = radial_columns(d,k,p)
            errors.append(abs(exact-predicted))
        if p==2:
            close(max(errors),0,2e-6)
        elif errors[-1] > .03 or errors[-1] > errors[0]/40:
            raise ArithmeticError((k,p,errors))
        print(f"k={k} p={p:4g} absolute errors "+", ".join(f"{x:.6g}" for x in errors))


def regime_checks():
    # Direct height distribution of the exponential gauge. Entropy of a gamma
    # plus the exact covariance term recovers A_d with no asymptotics.
    from scipy.special import digamma
    for d in (1,2,10,100,1000):
        A = lgamma(d+1)+d-d/2*log((d+1)*(d+2))
        loss = d*(log((d+1)*(d+2))-2*digamma(d+1))
        close(gamma.entropy(d+1)-1-loss/2,A,2e-8)
        print(f"d={d:4d} logdet loss={loss:.8f} gauge excess={A:.8f} "
              f"deviation from limit formula={A-log(2*pi*d)/2+1.5:.8f}")


if __name__ == "__main__":
    endpoint_checks()
    growth_checks()
    determinant_checks()
    regime_checks()
