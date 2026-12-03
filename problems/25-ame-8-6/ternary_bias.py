"""Four-site probability constraints for order-three local symmetry spectra."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from pathlib import Path
import json

def counts(n):
    return [(i,j) for i in range(n+1) for j in range(n-i+1)]

def cases():
    for alpha,beta in [((3,2,1),(3,1,2)),((4,2,0),(4,0,2)),((5,1,0),(5,0,1)),((4,1,1),(0,3,3))]:
        for k in range(9):
            if alpha!=(4,1,1) and k>4:continue
            yield [(8-k,alpha),(k,beta)]

def system(groups, residue):
    groups=[(n,s) for n,s in groups if n]
    columns=[h for h in product(*(counts(n) for n,s in groups))
             if sum(i+2*j for i,j in h)%3==residue and all(
                 all(not m or s[t] for t,m in enumerate((n-i-j,i,j)))
                 for (i,j),(n,s) in zip(h,groups))]
    tests=[h for h in product(*(counts(min(n,4)) for n,s in groups))
           if sum(i+j for i,j in h)<=4]
    mat=[[prod(comb(i,a)*comb(j,b) for (i,j),(a,b) in zip(h,test))
          for h in columns] for test in tests]
    rhs=[prod(comb(n,a)*comb(n-a,b)*Q(s[1],6)**a*Q(s[2],6)**b
              for (n,s),(a,b) in zip(groups,test)) for test in tests]
    return columns,mat,rhs

def key(groups,r):return str((groups,r))

def generate():
    from scipy.optimize import linprog
    import numpy as np
    cert={}
    for g in cases():
        for r in range(3):
            col,mat,b=system(g,r)
            A=np.array(mat,dtype=float)
            target=np.array(b,dtype=float)
            dual=linprog(target,A_ub=-A.T,b_ub=np.zeros(len(col)),bounds=(-1,1))
            assert dual.success
            if dual.fun < -1e-8:
                y=[Q(float(a)).limit_denominator(100000) for a in dual.x]
                y[0]-=min(0,min(sum(v*l for v,l in zip(y,c)) for c in zip(*mat)))
                assert sum(v*l for v,l in zip(y,b))<0
                cert[key(g,r)]=['dual',[[i,str(t)] for i,t in enumerate(y) if t]]
            else:
                res=linprog(np.arange(len(col)),A_eq=A,b_eq=target)
                assert res.success
                inds=np.flatnonzero(res.x>1e-10).tolist()
                from scipy.linalg import qr
                _,_,piv=qr(A[:,inds].T,pivoting=True)
                eqs=[[Q(mat[j][i]) for i in inds]+[b[j]] for j in piv[:len(inds)]]
                for j in range(len(inds)):
                    k=next(k for k in range(j,len(inds)) if eqs[k][j])
                    eqs[j],eqs[k]=eqs[k],eqs[j]
                    eqs[j]=[v/eqs[j][j] for v in eqs[j]]
                    for k in range(len(inds)):
                        if k!=j and eqs[k][j]:
                            eqs[k]=[v-eqs[k][j]*w for v,w in zip(eqs[k],eqs[j])]
                weights=[row[-1] for row in eqs]
                cert[key(g,r)]=['primal',[[i,str(v)] for i,v in zip(inds,weights)]]
            print(g,r,cert[key(g,r)][0],flush=True)
    return cert

def check(cert):
    total={}
    for g in cases():
        for r in range(3):
            col,A,b=system(g,r)
            typ,sparse=cert[key(g,r)]
            if typ=='dual':
                assert all(sum(Q(t)*row[i] for i,t in sparse)>=0 for row in zip(*A))
                assert sum(Q(t)*b[i] for i,t in sparse)<0
            else:
                assert typ=='primal' and all(Q(t)>=0 for _,t in sparse)
                assert all(sum(Q(t)*row[i] for i,t in sparse)==v for row,v in zip(A,b))
            total[typ]=total.get(typ,0)+1
    print(total)

if __name__=='__main__':
    import sys
    path=Path(__file__).with_name('ternary_bias.json')
    if '--generate' in sys.argv:
        path.write_text(json.dumps(generate(),indent=1)+'\n')
    check(json.loads(path.read_text()))
