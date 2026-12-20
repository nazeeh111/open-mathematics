"""Exact Laurent checks for the signed reductions and four-stage length-ten patterns."""
from itertools import product
from fractions import Fraction

def matrix(*terms):
    return {(r,c,k):t for r,c,k,t in terms if t}

def mult(*args):
    a=args[0]
    for b in args[1:]:
        o={}
        for (i,j,u),x in a.items():
            for (k,l,v),y in b.items():
                if j==k:
                    ix=(i,l,u+v)
                    o[ix]=o.get(ix,0)+x*y
        a={i:t for i,t in o.items() if t}
    return a

def scale(a,s):
    return {k:t*s for k,t in a.items()}

def diag(m,n,t=1):
    return matrix((0,0,m,1),(1,1,n,t))

def rotation(t,s=1):
    return matrix((0,0,0,s),(0,1,0,-t),(1,0,0,t),(1,1,0,s))

def D(n):
    return diag(0,n)

def U(k):
    # Define directly from the signed rows instead of the L(y) formula.
    return matrix((0,0,-k,1),(0,0,k,1),(1,0,0,1),(1,0,-k,-1),(1,0,k,1),
                  (0,1,0,-1),(0,1,-k,-1),(0,1,k,1),(1,1,-k,1),(1,1,k,1))

def isbinary(M,n,q):
    for i in (0,1):
        f={k:t for (r,c,k),t in M.items() if i==r and c==0}
        if set(f)!=set(range(n)) or any(abs(t)!=q for t in f.values()): return False
    assert all(sum(M[i,0,j]*M[i,0,j+d] for j in range(n-d) for i in (0,1))==0 for d in range(1,n))
    return True

h=rotation(1)
ht=rotation(-1)
assert mult(ht,h)==scale(D(0),2)
for k in (-11,-3,-1,1,3,11):
    # Reinsert H^3 around U, with one conjugation and its inverse.
    g=diag(k,0)
    gi=diag(-k,0)
    long=mult(h,g,ht,gi,ht,U(k),ht,g,h,gi,h)
    assert long==scale(U(k),8)
    if k==3:
        m=mult(h,D(1),diag(k,k),long,D(2),h)
        assert isbinary(m,10,8)
        for r in (0,1): print(''.join('+' if m[r,0,i]>0 else '-' for i in range(10)))
print('HH and nested H^3 P5 H^3 identities passed. H^4 P5 H^4 gives binary output after /8.')

# All representatives with centered unit step, arbitrary signs, row swaps
# and bounded relative left and right shifts; exhaustive inside these bounds.
swap=matrix((0,1,0,1),(1,0,0,1))
tests=0
for k,a,b,c,p,f,g in product((-1,1),(-1,1),(-1,1),(-1,1),(D(0),swap),range(-4,5),range(-4,5)):
    m=mult(h,diag(0,f,a),p,diag(0,0,b),U(k),diag(0,g,c),h)
    assert any(abs(t)!=2 for (i,j,l),t in m.items() if j==0)
    tests+=1
print('single sandwich has no ternary output in',tests,'cases')

valid=set()
examined=0
for u,d,e,v in product(range(1,7),repeat=4):
    if u+d+e+v!=9: continue
    for eps,xi,eta,zeta in product((-1,1),repeat=4):
        m=mult(h,D(u),rotation(eps),D(d),rotation(xi,2),D(e),rotation(eta),D(v),rotation(zeta))
        examined+=1
        if isbinary(m,10,2):
            assert d==e
            valid.add((u,d,v,eps,xi,eta,zeta))
patterns={(u,d,v,eps*eta) for u,d,v,eps,xi,eta,zeta in valid}
assert patterns=={(1,3,2,-1),(2,3,1,-1),(3,1,4,1),(4,1,3,1)} and len(valid)==32
print(len(valid),'of',examined,'four-stage candidates passed',sorted(patterns))
