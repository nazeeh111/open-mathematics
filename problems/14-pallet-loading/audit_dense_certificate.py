"""End-to-end checks for the independent certificate and original axes."""
from dense_certificate import certify, read, refutes, verify
from dense_glue import construct
from itertools import product
from fractions import Fraction
from collections import Counter

counts = Counter()


def check(ok, message="check failed"):
    if not ok:
        raise ArithmeticError(message)


def valid(args, code, tile=True):
    W,H,a,b,n = args
    check(verify(*args, code) and not refutes(*args), args)
    check(verify(*args, certify(*args)), args)
    if tile:
        for j in (0, n//3, n-1):
            x,y,w,h = read(*args, code, j)
            check(0 <= x <= W-w and 0 <= y <= H-h and {a,b} == {w,h})
            counts['indexed tiles'] += 1
    counts['verified'] += 1


def make(k,t,p,q,s,e,f):
    # Construct wall lengths from the raw residues alone, using CRT
    # and modular inversion, independent of dense_glue.
    h = t+4
    ell = h+s
    a,b = k*h-1,k*ell-1
    W = b*(e*pow(b,-1,a)%a) + a*(-f*t*pow(a,-1,b)%b) + p*a*b
    H = b*(e*t*pow(b,-1,a)%a) + a*(-f*pow(a,-1,b)%b) + q*a*b
    return W, H, a, b, W*H//(a*b)


def main():
    sample = (13025,13065,44,47,82288)
    valid(sample,'00')
    check(certify(*sample) == '00')
    for code in ('01','10','',None,1,False,'0','001','0_',' 1','１１'):
        check(not verify(*sample,code))
        try:
            read(*sample,code,0)
        except ValueError:
            counts['rejected codes'] += 1
        else:
            raise ArithmeticError(code)
    for j in (True,-1,82288,82289,0.0):
        try:
            read(*sample,'00',j)
        except IndexError:
            counts['rejected indices'] += 1
        else:
            raise ArithmeticError(j)
    for item in (True,-1,0,1.0,None):
        for j in range(5):
            a = sample[:j] + (item,) + sample[j+1:]
            check(certify(*a) is None)
            counts['rejected arguments'] += 1
    for options in [(3,16,15,1,1,41,5,5,True,1),(4,3,2,4,3,1,1,1,1,1)]:
        try:
            construct(*options)
        except ValueError:
            counts['invalid parameters'] += 1
        else:
            raise ArithmeticError(options)
    for k in (3,4,6,13,2**35+3):
        for s,e,f in product((-1,1), repeat=3):
            cost = (s!=e)+(s!=f)
            t0 = k*(4*k*k-3*k+1)+2
            P,Q = 4*(k-1)-3+cost, 6*(k-1)-3+cost
            upper = k*k*29*7//(2*(k-1)**2)
            for kind, (p,q,t) in enumerate([(P,Q,t0),
                        (4*k+29,33*k+7,k*upper+k-1),
                        (33*k+7,4*k+29,k*upper),
                        (4*k,33*k,k-1)]):
                W,H,a,b,n = make(k,t,p,q,s,e,f)
                valid((W,H,a,b,n),'00',k<10 or e==f==s==1)
                for i,j in product((0,1),repeat=2):
                    x,y = (H,W) if i else (W,H)
                    u,v = (b,a) if j else (a,b)
                    data = (13*x+4,13*y+7,13*u,13*v,n-1)
                    valid(data,str(i)+str(j),k==3 and e==f==s==1)
                check(refutes(W,H,a,b,n+1))
                check(not verify(W,H,a,b,n+1,'00'))
                counts['area upper'] += 1
            p,q = 4*k+6,5*k+10
            top = Fraction(k*k*(2*p+3)*(2*q+3),8*(k-1)**2)+Fraction(2,k*(k-1))
            for m in (int(top)-1,int(top),int(top)+1):
                data = make(k,k*m,p,q,s,e,f)
                check(refutes(*data) == (m>=top))
                check(not refutes(*data[:-1],data[-1]-1))
                check(certify(*data) is None)
                counts['diamond boundary'] += 1
    print('PASS',dict(counts))


if __name__ == '__main__':
    main()
