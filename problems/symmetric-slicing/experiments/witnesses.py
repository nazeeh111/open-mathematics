"""Monte Carlo with complete d+2 samples, direct determinant bias and a nested trap.
The simulation has sampling error. Exact answers are derived in powers.py.
"""
import numpy as np

SEED = 610832
N = 2000000
BATCH = 20000


def simulate():
    generator = np.random.Generator(np.random.PCG64(SEED))
    retained = trapped = both = first = 0
    weight = weighted_trap = 0.
    for _ in range(N // BATCH):
        samples = generator.uniform(-1, 1, (BATCH, 5, 3))
        u, v, w, a, b = samples.transpose(1, 0, 2)
        cof = np.stack((np.cross(v,w), np.cross(w,u), np.cross(u,v)), axis=1)
        det = np.einsum("bi,bi->b", u, cof[:, 0, :])
        # Cramer's rule without division. Degenerate samples are excluded.
        def inside(y):
            return np.abs(np.einsum("bji,bi->bj", cof, y)).sum(1) <= np.abs(det)
        yes = (det != 0) & inside(a) & inside(b)
        ok = np.abs(samples).sum(2) <= 2
        x = ok[:, :3].all(1)
        z = ok.all(1)
        if np.any(yes & (x != z)):
            raise ArithmeticError("failure of convex containment")
        retained += int(yes.sum())
        trapped += int(z.sum())
        both += int((yes & z).sum())
        first += int(x.sum())
        weight += float((det**2).sum())
        weighted_trap += float((det[x]**2).sum())
    print(f"NumPy {np.__version__} PCG64 seed {SEED} trials {N}")
    print(f"retained {retained} all trapped {trapped} both {both}")
    for label, estimate, target, count in [
        ("first three", first/N, (5/6)**3, N),
        ("all five", trapped/N, (5/6)**5, N),
        ("two witnesses", retained/N, 1/162, N),
        ("conditioned trap", both/retained, 343/1000, retained),
    ]:
        se = (target*(1-target)/count)**.5
        if abs(estimate-target) > 6*se:
            raise ArithmeticError(label)
        print(f"{label:22s} observed {estimate:.8f} expected {target:.8f} s.e. {se:.8f}")
    print(f"weight-averaged trap   observed {weighted_trap/weight:.8f} expected 0.34300000")
    if abs(weighted_trap/weight-.343) > .006:
        raise ArithmeticError("unexpected bias estimate")


if __name__ == "__main__":
    simulate()
