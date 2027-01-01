"""Shape fitting with planar Laurent maps and physical-space point sources.

The numerical experiment uses truncated models. It does not numerically
evaluate monodromy or the infinite angular coefficient test in the proof.
Parameters are (center.real, center.imag, a, b1.real, b1.imag, ...).
"""

from __future__ import annotations

from functools import lru_cache

import numpy as np
from scipy import linalg, special


def _unpack(parameters):
    v = np.asarray(parameters, float)
    if v.ndim != 1 or len(v) < 3 or len(v) % 2 == 0 or not np.isfinite(v).all() or v[2] <= 0:
        raise ValueError("expected a center, positive scale and pairs of real coefficients")
    return complex(*v[:2]), v[2], v[3::2] + 1j * v[4::2]


def budget(parameters):
    """Sum of j|b_j| divided by a. Below one is a sufficient injectivity test."""
    _, a, b = _unpack(parameters)
    return float(np.arange(1, len(b) + 1) @ abs(b) / a)


def wall(parameters, count, offset=0.0):
    """Return complex position, tangent and second derivative on a uniform angular grid.

    This evaluates a parametrization. The caller must check injectivity.
    """
    b, a, coeff = _unpack(parameters)
    if type(count) is not int or count < 3 or not np.isfinite(offset):
        raise ValueError("invalid grid")
    modes = np.r_[1, 0, -np.arange(1, len(coeff) + 1)]
    e = np.exp((2j * np.pi / count) * (np.arange(count)[:, None] + offset) * modes)
    c = np.r_[a, b, coeff]
    return tuple(e @ (c * (1j * modes) ** d) for d in range(3))


def _velocities(size, j):
    t = np.exp(2j * np.pi * np.arange(size) / size)
    out = np.empty((size, 3 + 2 * j), complex)
    out[:, 0] = 1.0
    out[:, 1] = 1j
    out[:, 2] = t
    out[:, 3::2] = t[:, None] ** -np.arange(1, j + 1)
    out[:, 4::2] = 1j * out[:, 3::2]
    return out


def source_model(k, incident, receivers, parameters, *, order=64, scale=0.70, sensitivity=True):
    """Independent MFS predictions and approximate continuum shape derivatives.

    The shape derivative is the outgoing solution with trace minus the
    normal velocity times the normal derivative of the total pressure.
    The derivative of the numerical least-squares solver is not used.
    """
    rc = np.asarray(receivers, float)
    if (
        not np.isfinite([k, incident, scale]).all()
        or k <= 0
        or not 0 < scale < 1
        or type(order) is not int
        or order < 12
        or rc.ndim != 1
        or not len(rc)
        or not np.isfinite(rc).all()
    ):
        raise ValueError("invalid observation geometry")
    center, _, b = _unpack(parameters)
    if budget(parameters) >= 1 / np.sqrt(2):
        raise ValueError("star-shaped source placement is not guaranteed")
    # Vectors x-center and -i*x' both differ from a*exp(it) by at most
    # a*budget. The angle between them is then less than pi/2, so a
    # radial contraction about the center places every source inside.
    src = center + scale * (wall(parameters, order, 0.37)[0] - center)
    n = 2 * order
    x, t, _ = wall(parameters, n)
    normal = -1j * t / abs(t)
    diff = x[:, None] - src
    dist = abs(diff)
    mat = 0.25j * special.hankel1(0, k * dist)
    incident_dir = np.exp(1j * incident)
    plane = np.exp(1j * k * (x * incident_dir.conjugate()).real)
    factor = np.exp(0.25j * np.pi) / np.sqrt(8 * np.pi * k)
    far = factor * np.exp(-1j * k * (np.exp(-1j * rc[:, None]) * src).real)
    inverse = linalg.pinv(mat, rtol=1e-12)
    strengths = -(inverse @ plane)
    prediction = far @ strengths
    trace = wall(parameters, n + 1, 0.23)[0]
    err = 0.25j * special.hankel1(0, k * abs(trace[:, None] - src)) @ strengths
    err += np.exp(1j * k * (trace * incident_dir.conjugate()).real)
    derivative = None
    if sensitivity:
        dn = -0.25j * k * special.hankel1(1, k * dist) * (diff * normal[:, None].conj()).real / dist
        q = dn @ strengths + 1j * k * (normal * incident_dir.conjugate()).real * plane
        speed = (_velocities(n, len(b)) * normal[:, None].conj()).real
        derivative = -far @ (inverse @ (speed * q[:, None]))
    if not np.isfinite(prediction).all() or not np.isfinite(err).all():
        raise ArithmeticError("nonfinite source fit")
    return prediction, derivative, float(np.max(abs(err)))


def fit(
    k,
    incident,
    receivers,
    readings,
    *,
    degree=5,
    start=0.75,
    noise=0.0,
    order=64,
    steps=13,
    max_budget=0.63,
    trust=None,
    initial=None,
):
    """Local damped Gauss-Newton iterations with explicit prediction history.

    A prior on the allowable coefficients keeps all trial maps injective.
    The noise is the absolute complex error level used for early stopping.
    Setting trust to a positive length limits the Euclidean norm of each
    coefficient step and shrinks higher modes when the residual is large.
    """
    rc = np.asarray(receivers, float)
    y = np.asarray(readings, complex)
    if (
        type(degree) is not int
        or degree < 0
        or rc.ndim != 1
        or rc.shape != y.shape
        or not np.isfinite(y).all()
        or not np.isfinite(rc).all()
        or len(y) * 2 < 3 + 2 * degree
        or (trust is not None and (not np.isfinite(trust) or trust <= 0))
        or type(steps) is not int
        or steps < 1
        or not 0 < max_budget < 1 / np.sqrt(2)
        or not np.isfinite([start, noise]).all()
        or noise < 0
        or start <= 0
    ):
        raise ValueError("invalid data, model dimension or search settings")
    v = np.zeros(3 + 2 * degree)
    v[2] = start
    if initial is not None:
        x0 = np.asarray(initial, float)
        if x0.shape != v.shape or budget(x0) > max_budget:
            raise ValueError("initial map outside the fitted family")
        v[:] = x0
    history = []

    def record(v):
        pred, jac, boundary = source_model(k, incident, rc, v, order=order)
        e = pred - y
        r = np.r_[e.real, e.imag]
        mat = np.vstack((jac.real, jac.imag))
        history.append(
            dict(
                parameters=v.tolist(),
                residual=float(np.sqrt(np.mean(abs(e) ** 2))),
                boundary=boundary,
                budget=budget(v),
            )
        )
        return r, mat

    for step in range(steps + 1):
        r, J = record(v)
        norm = np.linalg.norm(r)
        if norm <= 1.02 * max(noise, 2e-10) * np.sqrt(len(y)) or step == steps:
            break
        # Increasing the number of available modes across iterations avoids
        # spending high orders on the initial error in scale or translation.
        active = min(len(v), 5 + 2 * step)
        ident = np.eye(active)
        accepted = False
        # During a restart, bound updates and penalize the candidate
        # coefficients (not only their increments). This lets an inaccurate
        # fit move back into the feasible region after reaching its boundary.
        if trust is not None:
            mu = min(0.25, 2 * history[-1]["residual"])
            penalty = mu * np.r_[np.zeros(3), np.repeat(np.arange(1, (active - 3) // 2 + 1), 2)]
            mat = np.vstack((J[:, :active], np.diag(penalty)))
            rhs = -np.r_[r, penalty * v[:active], np.zeros(active)]
            damping_grid = (
                1.0e-5,
                0.01,
                0.05,
                0.125,
                0.25,
                0.5,
                1.0,
                2.0,
                4.0,
                8.0,
                16.0,
                32.0,
                64.0,
            )
        else:
            mat = J[:, :active]
            rhs = -np.r_[r, np.zeros(active)]
            damping_grid = (1.0e-5, 1.0e-3, 0.03, 0.3)
        for damping in damping_grid:
            system = np.vstack((mat, damping * ident))
            delta = linalg.lstsq(system, rhs)[0]
            if trust is not None and np.linalg.norm(delta) > trust:
                continue
            for alpha in (1.0, 0.5, 0.25, 0.125, 0.0625, 0.03125):
                q = v.copy()
                q[:active] += alpha * delta
                if q[2] <= 0 or budget(q) > max_budget:
                    continue
                pred, _, _ = source_model(k, incident, rc, q, order=order, sensitivity=False)
                if np.linalg.norm(pred - y) < (1.0 - 1e-7) * norm:
                    v = q
                    accepted = True
                    break
            if accepted:
                break
        if not accepted:
            break
    return v, history


@lru_cache(maxsize=12)
def _ellipses(k, incident, angles, start, degree, order, max_budget):
    # No observations are cached. A translated far field requires only
    # a phase change, so 39 solves give 975 possible starting maps.
    choices = [0j]
    if degree:
        choices.extend(min(0.22, 0.95 * max_budget) * np.exp(1j * np.arange(12) * np.pi / 6))
    models, patterns = [], []
    for a in (0.9 * start, start, 1.1 * start):
        for c in choices:
            v = np.zeros(3 + 2 * degree)
            v[2] = a
            if degree:
                v[3:5] = a * c.real, a * c.imag
            f, _, _ = source_model(k, incident, angles, v, order=order, sensitivity=False)
            models.append(v)
            patterns.append(f)
    return np.array(models), np.array(patterns)


def _seed(
    k, incident, receivers, readings, *, start=0.75, degree=5, order=64, max_budget=0.63, **unused
):
    angles = np.asarray(receivers, float)
    models, predictions = _ellipses(k, incident, tuple(angles), start, degree, order, max_budget)
    grid = start * np.linspace(-0.2, 0.2, 5)
    centers = (grid[:, None] + 1j * grid[None, :]).ravel()
    q = np.exp(1j * incident) - np.exp(1j * angles)
    phase = np.exp(1j * k * (q.conj() * centers[:, None]).real)
    error = np.linalg.norm(phase[:, None, :] * predictions - readings, axis=2)
    i, j = np.unravel_index(np.argmin(error), error.shape)
    initial = models[j].copy()
    initial[:2] = centers[i].real, centers[i].imag
    return initial


def guarded_fit(k, incident, receivers, readings, *, trigger, trust, **settings):
    """Retry large measured discrepancies using shorter, damped updates.

    The restart uses translated disks and ellipses at three scales.
    Both passes use the same measurements. Select on the observed residual.
    Return coefficients, descent history of the selected fit and an audit
    record with both attempts. No unmeasured angles enter this rule.
    """
    if "initial" in settings:
        raise ValueError("guarded_fit chooses its own starting maps")
    if not np.isfinite([trigger, trust]).all() or trigger <= 0 or trust <= 0:
        raise ValueError("positive retry threshold and step bound required")
    args = (k, incident, receivers, readings)
    base, first = fit(*args, **settings)
    used = "base"
    retry = None
    v, path = base, first
    if first[-1]["residual"] > trigger:
        initial = _seed(*args, **settings)
        q, retry = fit(*args, trust=trust, initial=initial, **settings)
        if retry[-1]["residual"] < first[-1]["residual"]:
            v, path = q, retry
            used = "restart"
    return v, path, dict(base=first, restart=retry, chosen=used)


def propose(k, incident, angles, parameters, used, *, order=72, damping=0.025):
    """Choose the next complex receiver from a finite angle menu.

    The criterion is the trace of the inverse regularized real normal matrix.
    This approximates mean squared shape error in the local linear model
    with equal component noise. It is not a worst-case certificate.
    """
    theta = np.asarray(angles, float)
    seen = tuple(used)
    if (
        len(seen) != len(set(seen))
        or len(seen) >= len(theta)
        or any(type(i) is not int or i < 0 or i >= len(theta) for i in seen)
        or not np.isfinite(damping)
        or damping <= 0
    ):
        raise ValueError("invalid design settings or exhausted menu")
    f, J, _ = source_model(k, incident, theta, parameters, order=order)
    M = damping**2 * np.eye(J.shape[1])
    for i in seen:
        M += np.real(np.outer(J[i].conj(), J[i]))
    score = {}
    for i in range(len(theta)):
        if i in seen:
            continue
        post = M + np.real(np.outer(J[i].conj(), J[i]))
        score[i] = float(np.trace(np.linalg.inv(post)))
    return dict(
        index=min(score, key=score.get),
        scores=score,
        predicted=f,
        before=float(np.trace(np.linalg.inv(M))),
    )
