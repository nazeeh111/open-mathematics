"""Alternating polar search for a six-site pure code in a 432-dimensional space."""
import argparse
from itertools import combinations, product
import numpy as np


def orbit_basis(prime, generators, check):
    words = np.array(list(product(range(prime), repeat=6)))
    powers = prime**np.arange(5,-1,-1)
    valid = words @ check % prime == 0
    vectors = []
    available = set(np.flatnonzero(valid))
    while available:
        r = words[min(available)]
        col = np.zeros(len(words),complex)
        col[r @ powers] = 1
        for dx,dz in generators:
            indices = np.flatnonzero(col)
            old = col.copy()
            for j in range(1, prime):
                ix = ((words[indices]+j*dx)%prime) @ powers
                exps = j*(words[indices] @ dz) + (j*(j-1)//2)*(dx @ dz)
                col[ix] = old[indices]*np.exp(2j*np.pi*(exps%prime)/prime)
        available.difference_update(np.flatnonzero(col))
        vectors.append(col/np.linalg.norm(col))
    v = np.array(vectors).T
    assert np.allclose(v.conj().T @ v,np.eye(v.shape[1]))
    return words,powers,v


def restriction(data, prime, dx, dz):
    words,powers,v = data
    targets = ((words+dx)%prime) @ powers
    phase = np.exp(2j*np.pi*(words@dz%prime)/prime)
    acted = np.empty_like(v)
    acted[targets] = phase[:,None]*v
    w = v.conj().T @ acted
    assert np.allclose(acted,v@w)
    return w


def basis(projections, dim):
    cols = []
    for p in projections:
        assert np.allclose(p@p,p) and np.allclose(p,p.conj().T)
        eig,u = np.linalg.eigh(p)
        assert sum(eig>0.5) == dim
        cols.append(u[:,-dim:])
    w = np.hstack(cols)
    assert np.allclose(w.conj().T@w,np.eye(len(w)))
    return w


class Frame:
    def __init__(self, i, j, bit, trit, xs, ys):
        e = np.eye(6,dtype=int)[i]-np.eye(6,dtype=int)[j]
        x = restriction(bit,2,e,0*e)
        z = restriction(bit,2,0*e,e)
        assert np.allclose(x@z,z@x)
        self.b = basis([(np.eye(16)+s*x)@(np.eye(16)+t*z)/4
                        for s,t in product((1,-1),repeat=2)],4)
        w = restriction(trit,3,(xs[i]-xs[j])*e,(ys[i]-ys[j])*e)
        self.bit_ops = (np.eye(16), x, z, x@z)
        self.trit_ops = (np.eye(27), w, w@w)
        omega = np.exp(2j*np.pi/3)
        self.t = basis([(np.eye(27)+omega**k*w+omega**(2*k)*(w@w))/3
                        for k in range(3)],9)

    @staticmethod
    def apply(state,b,t):
        tmp = (b@state.reshape(16,-1)).reshape(16,27,36)
        return t@tmp

    def blocks(self,state):
        x = self.apply(state,self.b.conj().T,self.t.conj().T)
        return x.reshape(4,4,3,9,36).transpose(0,2,1,3,4).reshape(12,36,36)

    def restore(self,blocks):
        z=blocks.reshape(4,3,4,9,36).transpose(0,2,1,3,4)
        return self.apply(z.reshape(16,27,36),self.b,self.t)

    def project(self,state):
        u,s,v=np.linalg.svd(self.blocks(state),full_matrices=False)
        return self.restore((u@v)/np.sqrt(12))

    def weyl_residual(self,state):
        flat=state.reshape(432,36)
        total=0.
        for b,t in product(self.bit_ops,self.trit_ops):
            image=self.apply(state,b,t).reshape(432,36)
            compressed=flat.conj().T@image
            total += np.vdot(compressed,compressed).real
        return total/36-1

    def residual(self,state):
        block=self.blocks(state)
        gram=block.conj().transpose(0,2,1)@block-np.eye(36)/12
        return np.vdot(gram,gram).real/3


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--steps',type=int,default=30)
    parser.add_argument('--seed',type=int,default=25)
    args=parser.parse_args()
    ones=np.ones(6,dtype=int)
    x=np.array([0,0,0,1,1,1]); y=np.array([0,1,2,0,1,2])
    bit=orbit_basis(2,[(ones,0*ones)],ones)
    trit=orbit_basis(3,[(ones,0*ones),(x,y)],ones)
    for p,g,data in [(2,[(ones,0*ones),(0*ones,ones)],bit),
                     (3,[(ones,0*ones),(0*ones,ones),(x,y)],trit)]:
        for a,b in g:
            op=restriction(data,p,a,b)
            assert np.allclose(op,np.eye(len(op)))
    frames=[Frame(i,j,bit,trit,x,y) for i,j in combinations(range(6),2)]
    rng=np.random.default_rng(args.seed)
    state=(rng.normal(size=(432,36))+1j*rng.normal(size=(432,36)))
    state=np.linalg.qr(state)[0].reshape(16,27,36)
    for frame in frames:
        assert abs(frame.residual(state)-frame.weyl_residual(state)) < 1e-10
        projected = frame.project(state)
        assert frame.residual(projected)<1e-20 and np.allclose(frame.restore(frame.blocks(state)),state)
    for it in range(args.steps+1):
        if it%10==0 or it==args.steps:
            res=[f.residual(state) for f in frames]
            print(it, sum(res), max(res),flush=True)
        if it<args.steps:
            s=sum(f.project(state) for f in frames).reshape(432,36)
            u,_,v=np.linalg.svd(s,full_matrices=False)
            state=(u@v).reshape(16,27,36)


if __name__=='__main__':
    main()
