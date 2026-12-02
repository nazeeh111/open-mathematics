"""Exact two-dimensional checks of the coordinate map and fixed-lattice pullback."""
from fractions import Fraction as Q
from math import e, erf, erfc, exp, log, pi, sqrt


def clip(vertices, normal, level):
    a, b = normal
    output = []
    for p, q in zip(vertices, vertices[1:] + vertices[:1]):
        vp = a*p[0] + b*p[1] - level
        vq = a*q[0] + b*q[1] - level
        if vp <= 0:
            output.append(p)
        if vp*vq < 0:
            t = vp / (vp-vq)
            output.append(tuple(x+t*(y-x) for x, y in zip(p, q)))
    return output


def area(vertices):
    return abs(sum(x*v-y*u for (x, y), (u, v) in
                   zip(vertices, vertices[1:] + vertices[:1]))) / 2


def shear_test(t):
    # B has rows (1,t), (0,1). The first two slabs alone imply |x_i| <= 2
    # for 0 <= t <= 1, by solving for x in the two slab coordinates.
    vertices = [(Q(-2), Q(-2)), (Q(2), Q(-2)), (Q(2), Q(2)), (Q(-2), Q(2))]
    for p, q in [(1, 0), (0, 1), (-1, 1)]:
        vx, vy = p+t*q, Q(q)
        normal = (vx, t*vx+vy)
        level = (vx*vx+vy*vy)/2
        for sign in [-1, 1]:
            vertices = clip(vertices, tuple(sign*z for z in normal), level)
    # The six inequalities contain the full pulled-back Voronoi cell.
    # Equal area certifies equality since the full convex cell has area one.
    assert area(vertices) == 1
    image = [(x+t*y, t*x/(1+t*t)+y) for x, y in vertices]
    assert max(abs(c) for point in image for c in point) <= Q(1, 2)
    assert area(image) * (1+t*t) == 1


def interval_heat_test(t, steps):
    """Midpoint quadrature for Y = Uniform[-1/2, 1/2] + N(0,t)."""
    sigma = sqrt(t)
    end = 0.5 + 12*sigma
    dx = end/steps
    entropy = fisher = mass = 0.0
    for i in range(steps):
        y = (i+0.5)*dx
        left, right = (y-0.5)/sigma, (y+0.5)/sigma
        p = (erfc(left/sqrt(2))-erfc(right/sqrt(2)))/2
        dp = (exp(-right**2/2)-exp(-left**2/2))/(sigma*sqrt(2*pi))
        mass += p
        entropy -= p*log(p)
        fisher += dp*dp/p
    assert abs(2*dx*mass-1) < 1e-10
    return 2*dx*entropy, 2*dx*fisher


if __name__ == "__main__":
    # For beta=v/2 the centered Gaussian interval mass is erf(1/(2 sqrt(v))).
    v = 1 / (2*pi*e)
    q = erf(1 / (2*sqrt(v)))
    bound = sqrt(2*(1-2*log(q)))
    assert 1.41912763 < bound < 1.41912765
    print(f"q = {q:.15f}; lower bound = {bound:.15f}; sqrt(2) = {sqrt(2):.15f}")
    # Independent numerical check of Lemma 3 at its reference variance.
    h, fisher = interval_heat_test(v, 8192)
    h2, fisher2 = interval_heat_test(v, 4096)
    assert max(abs(h-h2), abs(fisher-fisher2)) < 1e-9
    ratio = exp(2*h)
    mmse = v - v*v*fisher
    conditional = -log(ratio)/2
    gibbs = log(pi*v)/2 + mmse/v + log(q)
    assert conditional <= gibbs and ratio >= 2-2*log(q)
    assert mmse <= v*(1-1/ratio)
    print(f"unit interval: N(v)/v = {ratio:.10f}, posterior MSE = {mmse:.10f}")
    parameters = sorted({Q(k, d) for d in range(1, 33) for k in range(d+1)})
    for parameter in parameters:
        shear_test(parameter)
    print(f"{len(parameters)} rational shears: unit area, cube bounds and density verified")
