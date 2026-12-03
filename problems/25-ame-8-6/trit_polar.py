"""Polar projections on all balanced cuts in the rank-six ternary code."""
import argparse
from itertools import combinations, product

import numpy as np

from trit_six import logical_supports

OMEGA = np.exp(2j * np.pi / 3)
DIGITS = tuple(product(range(3), repeat=2))


def weyl(label):
    syndrome, displacement = label[:2], label[2:]
    out = np.zeros((9, 9), complex)
    for k, (u, v) in enumerate(DIGITS):
        index = 3*((u+displacement[0]) % 3) + (v+displacement[1]) % 3
        out[index, k] = OMEGA ** ((-u*syndrome[0]-v*syndrome[1]) % 3)
    return out


def cut_basis(labels):
    operators = [weyl(l) for l in sorted(labels)]
    eye = np.eye(9)
    x = operators[1]
    z = next((a for a in operators if not np.allclose(x@a, a@x)), None)
    if z is None:
        # Generate each joint eigenspace with two independent order-three Weyls.
        z = next(a for a in operators if all(abs(np.trace(a.conj().T@k)) < 1
                                             for k in (eye, x, x@x)))
        cols = []
        for i, j in DIGITS:
            p = (eye + OMEGA**i*x + OMEGA**(2*i)*(x@x)) @ (
                eye + OMEGA**j*z + OMEGA**(2*j)*(z@z)) / 9
            v = p[:, np.argmax(np.diag(p).real)]
            cols.append(v / np.linalg.norm(v))
        basis = np.stack(cols, axis=1)
        abelian = True
    else:
        p = (eye + z + z@z) / 3
        _, vectors = np.linalg.eigh((p+p.conj().T)/2)
        v = vectors[:, -3:]
        basis = np.column_stack((v, x@v, x@x@v))
        abelian = False
    assert np.allclose(basis.conj().T @ basis, eye)
    for a in operators:
        w = basis.conj().T @ a @ basis
        model = np.diag(np.diag(w)) if abelian else np.kron(
            np.trace(w.reshape(3,3,3,3), axis1=1, axis2=3)/3, np.eye(3))
        assert np.allclose(model, w)
    return basis, abelian


class Cut:
    def __init__(self, sites, labels):
        self.labels = sorted(labels)
        self.basis, self.abelian = cut_basis(labels)
        self.order = (0,) + tuple(s+1 for s in sites) + tuple(
            s+1 for s in range(8) if s not in sites)
        self.undo = np.argsort(self.order)
        self.scale = 144 if self.abelian else 48

    def arrange(self, state):
        return state.reshape((9,)+(2,)*8).transpose(self.order).reshape(9,16,16)

    def blocks(self, state):
        a = (self.basis.conj().T @ self.arrange(state).reshape(9,256))
        if self.abelian:
            return a.reshape(9,16,16)
        return a.reshape(3,3,16,16).transpose(0,2,1,3).reshape(1,48,48)

    def restore(self, a):
        if not self.abelian:
            a = a.reshape(3,16,3,16).transpose(0,2,1,3)
        x = self.basis @ a.reshape(9,256)
        return x.reshape((9,)+(2,)*8).transpose(self.undo).reshape(9,256)

    def project(self, state):
        u, _, vh = np.linalg.svd(self.blocks(state), full_matrices=False)
        return self.restore((u@vh) / np.sqrt(self.scale))

    def residual(self, state):
        a = self.blocks(state)
        g = a @ a.conj().transpose(0,2,1) - np.eye(a.shape[1])/self.scale
        return self.scale * np.vdot(g,g).real

    def weyl_residual(self, state):
        a = self.arrange(state)
        total = 0
        for label in self.labels:
            m = np.einsum('lij,lm,mkj->ik', a.conj(), weyl(label), a,
                          optimize=True)
            total += np.vdot(m,m).real
        return 16*total-1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--steps', type=int, default=30)
    parser.add_argument('--seed', type=int, default=25)
    args = parser.parse_args()
    rng = np.random.default_rng(args.seed)
    supports = logical_supports()
    cuts = []
    for sites in combinations(range(8),4):
        if 0 not in sites:
            continue
        mask = sum(1 << i for i in sites)
        labels = [l for l, ms in supports.items() if any(m & mask == m for m in ms)]
        cuts.append(Cut(sites, labels))
    assert sum(c.abelian for c in cuts) == 12 and len(cuts) == 35
    x = rng.normal(size=(9,256)) + 1j*rng.normal(size=(9,256))
    x /= np.linalg.norm(x)
    for c in cuts:
        assert np.allclose(c.restore(c.blocks(x)), x)
        assert abs(c.weyl_residual(x) - c.residual(x)) < 1e-9
        assert c.residual(c.project(x)) < 1e-24
    for step in range(args.steps+1):
        if step % 10 == 0 or step == args.steps:
            r = [c.residual(x) for c in cuts]
            print(step, 'sum', sum(r), 'max', max(r), flush=True)
        if step != args.steps:
            x = sum(c.project(x) for c in cuts)
            x /= np.linalg.norm(x)


if __name__ == '__main__':
    main()
