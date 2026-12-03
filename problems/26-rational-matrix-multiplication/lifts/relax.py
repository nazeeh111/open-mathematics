"""Search real 47-term decompositions from signed binary supports."""
import itertools

import numpy as np

from mod4 import HERE, NAMES


def tensor(f):
    return np.einsum('ir,jr,kr->ijk', *f, optimize=True)


def sign_search(f, target, rng):
    residual = tensor(f)-target
    nonzero = [(axis,i,r) for axis in range(3) for i,r in zip(*f[axis].nonzero())]
    for sweep in range(80):
        changed = False
        for index in rng.permutation(len(nonzero)):
            axis,i,r = nonzero[index]
            # View cyclically, with the changing mode along the outer axis.
            block = residual.transpose(axis,(axis+1)%3,(axis+2)%3)[i]
            delta = (-2*f[axis][i,r] *
                     np.outer(f[(axis+1)%3][:,r],f[(axis+2)%3][:,r]))
            if 2*np.vdot(delta,block)+np.vdot(delta,delta) < 0:
                f[axis][i,r] *= -1
                block += delta
                changed = True
        if not changed:
            break
    assert np.array_equal(residual,tensor(f)-target)
    return int(np.vdot(residual,residual))


def main():
    data = [[int(x,16) for x in l.split()] for l in (HERE/'binary.txt').read_text().splitlines()]
    target = np.zeros((16,16,16))
    for i,j,k in itertools.product(range(4), repeat=3):
        target[4*i+j,4*j+k,4*k+i] = 1
    unfolds = [target.transpose(i,(i+1)%3,(i+2)%3).reshape(16,256) for i in range(3)]
    rng = np.random.default_rng(47)
    for n,name in enumerate(NAMES):
        seed = np.array([[[float((row[3*n+a] >> i)&1) for row in data]
                          for i in range(16)] for a in range(3)])
        assert np.all((tensor(seed)-target)%2 == 0)
        for trial in range(3):
            f = [x.copy() for x in seed]
            if trial:
                f = [x*rng.choice((-1,1),size=x.shape) for x in f]
            signed = sign_search(f,target,rng)
            for step in range(700):
                for a in range(3):
                    v,w = f[(a+1)%3],f[(a+2)%3]
                    pairs = (v[:,None,:]*w[None,:,:]).reshape(256,47)
                    gram = pairs.T@pairs
                    gram.flat[::48] += 1e-8*np.maximum(np.diag(gram),1e-14)
                    f[a] = np.linalg.solve(gram,(unfolds[a]@pairs).T).T
                norms = np.maximum(np.linalg.norm(f,axis=1),1e-15)
                scale = np.prod(norms,axis=0)**(1/3)
                f = [matrix*(scale/length) for matrix,length in zip(f,norms)]
            loss = np.linalg.norm(tensor(f)-target)
            print(name,trial,signed,f'{loss:.9g}',flush=True)
            if loss < 1e-6:
                np.savez(HERE/f'candidate-{name}-{trial}.npz',factors=f)


if __name__ == '__main__':
    main()
