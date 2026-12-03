"""Interval tests for a stopping-time deletion on the canonical Markov word."""
from fractions import Fraction as Q
from verify import coordinate_oracle, main as check_interlacing


def check(n,u):
    R=n-2
    def bounds(a,b,side):
        def race(i,j,h):
            if j==0: return 0
            if j==R+1: return 1
            return u(n,i,j,h)
        selected=race(a+1,b+1,side)-race(a+1,b,1-side)
        rejected=0 if b==R else race(a,b+1,side)-race(a+1,b+1,1-side)
        return Q(selected),Q(rejected)

    def after_fraction(a,b,side):
        if b in (0,R): return Q(b==R)
        selected=bounds(a,b,1-side)[0]
        assert selected>0
        return (u(n-1,a+1,b,side)-u(n,a+1,b,1-side))/selected

    undecided=[]
    for a in range(2):
        for b in range(R):
            def needed(side):
                # Subtract already marked selection inflow from next vertex.
                s,z=bounds(a,b+1,side)
                mass=(s+z)*after_fraction(a,b+1,side)
                if a:
                    mass-=bounds(a-1,b+1,1-side)[0]*after_fraction(a-1,b+1,1-side)
                return mass
            # Total marked flow on this rejection edge must lie between
            # the previously marked rejection mass and its full edge mass.
            zlo=bounds(a,b,0)[1]
            zhi=bounds(a,b,1)[1]
            if needed(1)<zlo*after_fraction(a,b,0) or needed(0)>zhi:
                print(n,a,b,float(needed(0)),float(needed(1)),float(zlo*after_fraction(a,b,0)),float(zhi))
                return False
            if b<R-1 and (needed(0)<zhi*after_fraction(a,b,1) or needed(1)>zlo):
                undecided.append((a,b))
    assert not undecided, undecided
    return True

if __name__=='__main__':
    if not __debug__: raise SystemExit("Run without -O.")
    check_interlacing()
    u=coordinate_oracle()
    for n in (9,10,11):
        assert check(n,u) == (n in (9,10))
    print("Causal deletion succeeds at 9 and 10, and fails at 11.")
