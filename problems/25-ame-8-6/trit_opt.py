"""Numerical full-isometry search for the fixed trit_six stabilizer."""
import argparse
from itertools import combinations, product
import numpy as np
from trit_six import CHECKS, GRAPH, logical_supports

OMEGA = np.exp(2j*np.pi/3)
LOGICAL = np.array(tuple(product(range(3), repeat=2)))


def cuts(all_cuts=False):
    supports = logical_supports()
    for side in combinations(range(8), 4):
        if not all_cuts and 0 not in side:
            continue
        mask = sum(1 << i for i in side)
        order = side + tuple(i for i in range(8) if i not in side) + (8,)
        index, phase = [], []
        for label, spans in supports.items():
            if not any(mask & m == m for m in spans):
                continue
            h, v = label[:2], label[2:]
            source = (LOGICAL - v) % 3
            index.append(source @ [3, 1])
            phase.append(OMEGA**((-source @ h) % 3))
        assert len(index) == 9
        yield order, np.argsort(order), np.array(index), np.array(phase)


def objective(V, frames, temperature=0):
    gradients = []
    residual = []
    for order, inverse, idx, phase in frames:
        x = V.reshape((2,)*8+(9,)).transpose(order).reshape(16,16,9)
        # y[l,a,b,j] is x[a,b,j-v] times the Weyl phase.
        y = x[:,:,idx].transpose(2,0,1,3) * phase[:,None,None,:]
        y = y.reshape(9,16,144)
        m = y @ x.reshape(16,144).conj().T
        residual.append(16/81*np.vdot(m,m).real-1)
        g = (m.conj().transpose(0,2,1) @ y).sum(axis=0)
        gradients.append((64/81)*g.reshape((2,)*8+(9,)).transpose(inverse).reshape(256,9))
    residual = np.asarray(residual)
    weights = np.exp(temperature*(residual-max(residual)))
    weights *= len(weights)/sum(weights)
    grad = np.einsum("i,ijk->jk",weights,gradients)
    return residual, grad


def cost(r, temperature):
    if temperature == 0:
        return sum(r)
    m = max(r)
    return len(r)*(m+np.log(np.mean(np.exp(temperature*(r-m))))/temperature)



def physical(V, side=(0,1,2,3)):
    trits = np.array(list(product(range(3), repeat=8)))
    graph_phase = ((trits @ np.triu(GRAPH,1))*trits).sum(axis=1)
    exponent = graph_phase[:,None] + trits @ np.array(CHECKS).T @ LOGICAL.T
    basis = OMEGA**(exponent%3)/81
    tensor = (V @ basis.T/3).reshape((2,)*8+(3,)*8)
    ordered = side + tuple(i for i in range(8) if i not in side)
    axes = tuple(k for i in ordered for k in (i,i+8))
    matrix = tensor.transpose(axes).reshape(1296,1296)
    gram = matrix @ matrix.conj().T
    return 1296*np.vdot(gram,gram).real-1


def tangent(V, g):
    c = V.conj().T @ g
    return g-V@((c+c.conj().T)/2)


def retract(W):
    q,r = np.linalg.qr(W)
    d = np.diag(r)
    return q*(d/np.abs(d))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--steps', type=int, default=180)
    parser.add_argument('--seed', type=int, default=25)
    parser.add_argument('--save')
    parser.add_argument('--load')
    parser.add_argument('--export', help='round to Eisenstein integer coefficients')
    parser.add_argument('--temperature', type=float, default=0.0)
    args = parser.parse_args()
    frames = list(cuts())
    rng = np.random.default_rng(args.seed)
    V = retract(rng.normal(size=(256,9))+1j*rng.normal(size=(256,9)))
    if args.load: V = np.load(args.load)
    t = args.temperature
    r,g = objective(V,frames,t)
    delta = np.zeros_like(V)
    delta[9,1] = 1j*1e-6
    fd = (cost(objective(V+delta,frames,t)[0],t)-cost(objective(V-delta,frames,t)[0],t))/2e-6
    print('gradient analytic/numeric',g[9,1].imag,fd,flush=True)
    assert abs(g[9,1].imag-fd) < 1e-6
    assert abs(physical(V)-r[0]) < 1e-9
    g = tangent(V,g)
    d = -g
    step = 0.1
    print(0,sum(r),max(r),flush=True)
    for k in range(1,args.steps+1):
        slope = np.vdot(g,d).real
        if slope >= 0:
            d = -g
            slope = -np.vdot(g,g).real
        while True:
            W = retract(V+step*d)
            nr,ng = objective(W,frames,t)
            if cost(nr,t) <= cost(r,t)+1e-4*step*slope:break
            step *= 0.5
            if step < 1e-12:raise RuntimeError('line search stalled')
        ng = tangent(W,ng)
        beta = max(0,np.vdot(ng,ng-tangent(W,g)).real/np.vdot(g,g).real)
        d = -ng + (beta if k%40 else 0)*tangent(W,d)
        V,r,g = W,nr,ng
        step = min(1.0,1.1*step)
        if k%20==0 or k==args.steps:print(k,sum(r),max(r),flush=True)
    full,_ = objective(V,list(cuts(True)))
    print('all 70 min/max; direct first cut',min(full),max(full),physical(V),flush=True)
    assert abs(physical(V)-r[0]) < 1e-9
    assert np.allclose(np.sort(full),np.repeat(np.sort(r),2))
    if args.save:np.save(args.save,V)
    if args.export: export_eisenstein(V,args.export)


def export_eisenstein(V, path):
    b = np.rint(2000*V.imag/np.sqrt(3)).astype(int)
    a = np.rint(1000*V.real+b/2).astype(int)
    data = np.stack((a,b),axis=-1).reshape(256,18)
    np.savetxt(path,data,fmt='%d')



if __name__ == '__main__':
    main()
