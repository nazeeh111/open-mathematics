"""Fit cyclic rank-47 schemes to tr(ABC) from cyclic Strassen-square seeds."""
import itertools
import math
import numpy as np

from aggregation_audit import U, V, W


def trace_tensor():
    target = np.zeros((16, 16, 16))
    for i, j, k in itertools.product(range(4), repeat=3):
        target[4*i+j, 4*j+k, 4*k+i] = 1
    return target


def seed():
    outer = np.array([(u, v, np.reshape(w, (2, 2)).T.flatten())
                      for u, v, w in zip(U, V, W)])
    terms = []
    for s, t in itertools.product(outer, repeat=2):
        terms.append([np.kron(x.reshape(2, 2), y.reshape(2, 2)).flatten()
                      for x, y in zip(s, t)])
    pool = {}
    for u, v, w in terms:
        signs = [x[np.flatnonzero(x)[0]] for x in (u, v, w)]
        key = tuple(tuple(x*s) for x, s in zip((u,v,w), signs))
        pool[key] = math.prod(signs)
    cubes, orbits = [], []
    while pool:
        key, sign = pool.popitem()
        u, v, w = key
        if u == v == w:
            cubes.append(np.array(u)*sign)
        else:
            assert pool.pop((v,w,u)) == pool.pop((w,u,v)) == sign
            orbits.append((np.array(u)*sign,v,w))
    return np.array(cubes, dtype=float), np.array(orbits, dtype=float)


def evaluate(cubes, orbits):
    u, v, w = orbits.transpose(1,0,2)
    term = np.einsum('ri,rj,rk->ijk', u,v,w, optimize=True)
    return (term + term.transpose(1,2,0) + term.transpose(2,0,1) +
            np.einsum('ri,rj,rk->ijk', cubes,cubes,cubes, optimize=True))


def objective(x, target):
    cubes, orbits = x[:32].reshape(2,16), x[32:].reshape(15,3,16)
    residual = evaluate(cubes,orbits) - target
    loss = np.vdot(residual,residual)/2
    def contract(a,b):
        return 3*(residual.reshape(16,256) @
                  (a[:,:,None]*b[:,None,:]).reshape(len(a),256).T).T
    u,v,w = orbits.transpose(1,0,2)
    grad = np.stack([contract(v,w),contract(w,u),contract(u,v)],axis=1)
    return loss, np.concatenate((contract(cubes,cubes).ravel(),grad.ravel()))


def minimize(x, target, steps):
    # L-BFGS two-loop recursion with Armijo backtracking.
    history = []
    loss, gradient = objective(x,target)
    for step in range(steps):
        q = gradient.copy()
        alpha = []
        for s,y,rho in reversed(history):
            a = rho*(s@q)
            alpha.append(a)
            q -= a*y
        if history:
            s,y,_ = history[-1]
            q *= s@y/(y@y)
        for (s,y,rho),a in zip(history,reversed(alpha)):
            q += s*(a-rho*(y@q))
        if gradient@q <= 0:
            q = gradient.copy()
            history.clear()
        eta = 1.
        for trial in range(48):
            point = x - eta*q
            newloss, newgrad = objective(point,target)
            if newloss <= loss-1e-4*eta*(gradient@q):
                break
            eta *= 0.5
        else:
            break
        s,y = point-x,newgrad-gradient
        if s@y > 1e-14*np.linalg.norm(s)*np.linalg.norm(y):
            history = (history+[(s,y,1/(s@y))])[-12:]
        x,loss,gradient = point,newloss,newgrad
        if loss < 1e-18:
            break
    return x,math.sqrt(2*loss)


def main():
    cubes,orbits = seed()
    target = trace_tensor()
    assert np.array_equal(evaluate(cubes,orbits),target)
    rng = np.random.default_rng(26)
    for removed in range(16):
        extra = orbits[removed].sum(axis=0)
        start = np.concatenate((cubes.ravel(),extra/np.linalg.norm(extra),
                                np.delete(orbits,removed,axis=0).ravel()))
        start += 0.01*rng.normal(size=start.shape)
        if removed == 0:
            d = rng.normal(size=start.shape)
            eps = 1e-6
            slope = (objective(start+eps*d,target)[0]-objective(start-eps*d,target)[0])/(2*eps)
            assert np.isclose(slope, objective(start,target)[1]@d,rtol=1e-7)
        x,error = minimize(start,target,1000)
        print(removed+1, f'{error:.9g}', flush=True)
        if error < 1e-6:
            np.save(f'cyclic-candidate-{removed+1}.npy',x)


if __name__ == '__main__':
    main()
