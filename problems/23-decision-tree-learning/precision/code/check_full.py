"""Check the real parameters on a deterministic 2,048-layer example.

The exact counts group control words by their nonempty containing layer.
The all-high control word belongs to every layer and is integrated separately.
One representative path suffices for any choices of the interchangeable
markers, with 2**682 different named active faces. This finite example is
for the gate and score calculations, not for the asymptotic growth rate.
"""
from math import comb


def check_probabilities():
    """Exact binomial and hypergeometric checks at admissible parameters."""
    g, m = 4, 2048
    den = 32*g
    checks = 0
    for h in (1, 2, 511, 1025, 2048):
        n = 2*g*m - g*(h-1)
        tau = (3*n+2*den-1)//(2*den)
        numerator = comb(n, tau)*(den-1)**(n-tau)
        denominator = den**n
        R = denominator//(8*numerator)
        assert denominator <= 16*R*numerator <= 2*denominator
        assert denominator <= 4**tau*numerator
        assert R >= 2
        assert 3*(n-tau) <= 2*(tau+1)*(den-1)
        assert 4*tau*(den-1) <= 7*(n-tau+1)
        # Probability of the same intersection size on two free sets
        # differing by r deletions and r insertions.
        for r in (0, 1, g, 8, 64, 255, 1024, 4096):
            total = comb(n, tau)
            H = [comb(r, j)*comb(n-r, tau-j) for j in range(min(tau, r)+1)]
            assert sum(H) == total
            hits = sum(w*comb(r, j)*(den-1)**(r-j) for j, w in enumerate(H))
            # Exact E[(4/5)**H] as a rational numerator over total*5**tau.
            mgf = sum(w*4**j*5**(tau-j) for j, w in enumerate(H))
            assert hits*4**r*5**tau <= (4*den+1)**r*mgf
            assert mgf*(5*n)**r <= (5*n-tau)**r*total*5**tau
            checks += 1
    print(f'{checks} exact intersection and moment checks')


def check_large_instance():
    m, g = 2048, 160
    b = 2*g*m
    tau = [0] + [(3*(2*m-a+1)+63)//64 for a in range(1, m+1)]
    z = [t+4*a for a, t in enumerate(tau)]
    # A single layer has one set of tau private positions, all in the
    # undeleted half. A double layer uses two sets with tau-1 common
    # private positions, plus one of two distinct removable markers.
    # In every complete triple, its middle layer is double. Put one
    # marker in the first deletion group and the other in the third.
    # All other deleted positions are fillers, outside every listed set.
    twin = {a for a in range(2, m, 3)}
    assert sum(tau)-len(twin) <= g*m
    assert all(1 <= tau[a] <= m//8 and z[a] > z[a-1]
               for a in range(1, m+1))
    assert m+1 not in twin and m not in twin
    assert len(twin)*2 <= g*m
    # Every chosen set is well below the size cutoff. One or two sets
    # automatically meet the limit on the list length by Chebyshev.
    assert (m+1) >= 64*32
    # Work in units 2**(-scale-|S|). Scale has one bit for majority,
    # plus a common denominator for Z and both bits of every layer.
    scale = 1+z[m]+2*m
    gate = [1 << (scale-1-e) for e in z]

    def nonempty(a, markers, y):
        # Sum over all nonempty control zero sets contained in layer a.
        # y is twice the mean of the chosen data bit. Other free data
        # bits have mean 1/2. The layer gate is still fair.
        if a in twin:
            size = 1 << (tau[a]-1)
            return gate[a]//4 * (2*(size-1) + size*(y+markers-1))
        return gate[a]//4 * ((1 << tau[a])-1)*y

    def empty(a, y, remaining):
        # When every control is high the first successful layer in
        # increasing order of prefix length determines positivity.
        # The majority and Z probabilities are already in gate[a].
        q4 = 2 if a in twin else y
        numerator = q4*gate[a]+(4-q4)*remaining
        assert numerator % 4 == 0
        return numerator//4

    E, U = [0]*(m+2), [0]*(m+2)
    for a in range(m, 0, -1):
        E[a] = empty(a, 1, E[a+1])
        U[a] = nonempty(a, 2, 1)+U[a+1]
    root = E[1]+U[1]
    root_weight = root+(1 << (scale-5))  # alpha=2**(-b-5)
    # Worst numerical cutoffs over t>=1, s>=2**(8m). The leaf lower
    # bound follows on fixing all the non-majority inputs high.
    assert comb(16*m+1, 8*m+1) >= 2**(8*m)
    depth = b+8*m+1+12
    assert (g+2)*m < depth
    checked = 0
    for a in range(1, m+1):
        # If the next layer is double, the first pin of D_a removes
        # one of its markers. Its possible nonempty control words are
        # the only positive words containing that position as a zero.
        future = U[a+1]+E[a+1]
        low = 0
        if a+1 in twin:
            low = nonempty(a+1, 2, 1)-nonempty(a+1, 1, 1)
            assert low > 0
        def value(y):
            return nonempty(a, 1, y)+U[a+1]+empty(a, y, E[a+1])

        def assess(pos, influence, pins, data, multiplicity=1):
            nonlocal checked
            assert pos >= 1 << (scale-4*a-6)
            assert pos <= 1 << (scale-4*a+7)
            assert influence >= 1 << (scale-4*a-6)
            # Upper round the floor to one unit if it is smaller. It
            # decreases over any consecutive equivalent control pins.
            floor = 1 << max(0, scale-5-(a-1)*g-pins)
            assert influence*64*depth >= pos+floor
            assert pos << (8*m+9) >= root_weight << (2*(a-1)+data)
            checked += multiplicity

        before, after = value(1), value(2)
        assert 2*before == value(0)+after
        # For an increasing bit the influence equals the difference
        # between the two child probabilities.
        assess(before, after-value(0), 0, 0)
        assess(after, 2*(after-2*low), 0, 1)
        assess(after-low, 2*(after-low), 1, 1, g-1)
        # Gate low removes the current layer, retaining the suffix.
        assess(after-low, 2*(after-future), g, 1)
    assert checked == m*(g+2)
    n = b+16*m+1+m+z[m]+m+len(twin)
    print(f'{m} layers on {n} inputs, {checked} admitted tests per path, '
          f'2^{len(twin)} distinct last active faces')


if __name__ == '__main__':
    check_probabilities()
    check_large_instance()
