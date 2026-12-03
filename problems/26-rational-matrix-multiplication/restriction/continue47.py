"""Progressively delete products from a 4x4 seed, refitting all factors."""
from fractions import Fraction
import json
from pathlib import Path
import sys

import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from search47 import target_tensor


def run(seed):
    target = target_tensor()
    unfold = [target.transpose(a,(a+1)%3,(a+2)%3).reshape(16,256) for a in range(3)]
    raw = json.loads(seed.read_text())
    orig = np.array([[[float(Fraction(x)) for x in v] for v in t] for t in raw])
    assert np.max(np.abs(np.einsum('ri,rj,rk->ijk',*orig.transpose(1,0,2))-target)) < 1e-9
    rng = np.random.default_rng(47)
    for start in range(8):
        factors = list(orig.transpose(1,2,0).copy())
        for new_size in range(len(orig)-1,46,-1):
            scores = []
            for i in range(3):
                v,w = factors[(i+1)%3],factors[(i+2)%3]
                pairs = (v[:,None,:]*w[None,:,:]).reshape(256,-1)
                gram = pairs.T@pairs
                gram.flat[::len(gram)+1] += 1e-9*np.maximum(gram.diagonal(),1e-14)
                inverse = np.linalg.inv(gram)
                optimum = unfold[i]@pairs@inverse
                scores.append(np.sum(optimum**2,axis=0)/inverse.diagonal())
            order = np.argsort(np.min(scores,axis=0))
            drop = order[0 if not start else rng.integers(min(6,start+1))]
            factors = [np.delete(x,drop,axis=1) for x in factors]
            for sweep in range(300):
                for i in range(3):
                    v,w = factors[(i+1)%3],factors[(i+2)%3]
                    pairs = (v[:,None,:]*w[None,:,:]).reshape(256,new_size)
                    gram = pairs.T@pairs
                    gram.flat[::new_size+1] += 1e-9*np.maximum(gram.diagonal(),1e-14)
                    factors[i] = np.linalg.solve(gram,(unfold[i]@pairs).T).T
                norms = np.maximum(np.linalg.norm(factors,axis=1),1e-14)
                geom = np.prod(norms,axis=0)**(1/3)
                factors = [m*(geom/n) for m,n in zip(factors,norms)]
        residual = np.linalg.norm(np.einsum('ir,jr,kr->ijk',*factors,optimize=True)-target)
        print(seed.name,start,f'{residual:.10g}',flush=True)
        if residual<1e-6:
            np.savez(seed.parent/f'candidate-{seed.stem}-{start}.npz',factors=factors)


if __name__=='__main__':
    for name in sys.argv[1:]:
        run(Path(name))
