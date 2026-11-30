"""First cohomology of A5 on H^1(C2^8,M), from the triangle presentation."""


def bits(v):
    while v:
        b = v & -v
        yield b.bit_length() - 1
        v ^= b


def apply(cols, v):
    t = 0
    for j in bits(v):
        t ^= cols[j]
    return t


class Tagged:
    def __init__(self):
        self.piv = {}

    def reduce(self, v, tag=0):
        while v and (r := self.piv.get(v.bit_length())) is not None:
            v ^= r[0]
            tag ^= r[1]
        return v, tag

    def put(self, v, tag=0):
        v, tag = self.reduce(v, tag)
        if v:
            self.piv[v.bit_length()] = v, tag
        return v, tag


def try_action(gens, G, ids, mul, p, rem, operators):
    D = len(rem)
    mask = (1 << D) - 1
    basis = Tagged()
    for i in range(D):
        basis.put(sum(ops[i] << (D * j) for j, ops in enumerate(operators)))
    kernels = Tagged()
    reps = []
    for j in range(8):
        for i in range(D):
            row = 0
            pos = 0
            for a in range(8):
                for b in range(a, 8):
                    if j == a or j == b:
                        k = b if j == a else a
                        row ^= operators[k][i] << (D * pos)
                    pos += 1
            w, z = kernels.put(row, 1 << (D * j + i))
            if not w:
                r, _ = basis.put(z, 1 << len(reps))
                if r:
                    reps.append(z)
    assert len(reps) == 486
    zinds = []
    for g in gens[1:]:
        h = g
        while mul(h, g) != G[0]:
            h = mul(h, g)
        cols = [p[ids[mul(h, G[k])]] for k in rem]
        dual = [sum(((v >> a) & 1) << b for b, v in enumerate(cols)) for a in range(D)]
        preimages = [mul(h, (1 << i, G[0][1]))[0] for i in range(8)]
        images = []
        for rep in reps:
            z = 0
            for i, x in enumerate(preimages):
                val = 0
                for j in bits(x):
                    val ^= apply(operators[j], val) ^ ((rep >> (D * j)) & mask)
                z ^= apply(dual, val) << (D * i)
            r, k = basis.reduce(z)
            assert not r
            images.append(k)
        zinds.append(images)
    a, b = zinds
    d = len(reps)
    c = [apply(a, y) for y in b]

    def norm(m, n, x):
        y = 0
        for _ in range(n):
            y ^= x
            x = apply(m, x)
        return y

    rel = Tagged()
    inn = Tagged()
    c5 = Tagged()
    for j in range(d):
        e = 1 << j
        assert apply(a, a[j]) == e and apply(b, apply(b, b[j])) == e
        assert apply(c, apply(c, apply(c, apply(c, c[j])))) == e
        c5.put(e ^ c[j])
        inn.put((e ^ a[j]) | ((e ^ b[j]) << d))
        rel.put(norm(a, 2, e) | (norm(c, 5, e) << (2 * d)))
        rel.put((norm(b, 3, e) << d) | (norm(c, 5, a[j]) << (2 * d)))
    return 2 * d - len(rel.piv) - len(inn.piv), d - len(c5.piv)


def fixed_second(G, ids, mul, p, rem, words, c5, h15):
    """Compute H²(V,M)^C5 in an equivariant minimal free resolution."""
    D = len(rem)
    e = G[0]
    powers = [e]
    for _ in range(4):
        powers.append(mul(powers[-1], c5))
    assert mul(powers[-1], c5) == e

    def dual(ginv):
        columns = [p[ids[mul(ginv, G[i])]] for i in rem]
        return [
            sum(((v >> a) & 1) << b for b, v in enumerate(columns)) for a in range(D)
        ]

    def on_base(g, v):
        return mul(g, (v, e[1]))[0]

    dop = [dual(powers[-k % 5]) for k in range(5)]
    ops = []
    for j in range(8):
        coefficient = set()
        for k, g in enumerate(powers):
            pre = on_base(powers[-k % 5], 1 << j)
            for i in bits(pre):
                coefficient ^= {0, on_base(g, 1 << i)}
        # Apply the F2[V] augmentation-ideal element y_j to M.
        mat = [0] * D
        for v in coefficient:
            for i, z in enumerate(dual((v, e[1]))):
                mat[i] ^= z
        ops.append(mat)

    def differential(k):
        nxt = {w: i for i, w in enumerate(words[k + 1])}
        cols = []
        for w in words[k]:
            pos = [D * nxt[tuple(sorted((*w, j)))] for j in range(8)]
            cols.extend(sum(ops[j][i] << pos[j] for j in range(8)) for i in range(D))
        return cols

    def polynomial_actions(k):
        index = {w: i for i, w in enumerate(words[k])}
        matrices = []
        for t in range(5):
            h = powers[-t % 5]
            image = [
                [j for j in range(8) if (on_base(h, 1 << j) >> i) & 1] for i in range(8)
            ]
            mat = []
            for w in words[k]:
                terms = {()}
                for i in w:
                    nxt = set()
                    for u in terms:
                        for j in image[i]:
                            nxt ^= {tuple(sorted((*u, j)))}
                    terms = nxt
                mat.append([index[u] for u in terms])
            matrices.append(mat)
        return matrices

    sizes = []
    ranks = []
    for k in range(3):
        cols = differential(k)
        matrices = polynomial_actions(k)
        fixed = Tagged()
        boundaries = Tagged()
        for wi in range(len(words[k])):
            for mi in range(D):
                v = 0
                for t in range(5):
                    v ^= sum(dop[t][mi] << (D * u) for u in matrices[t][wi])
                reduced, _ = fixed.put(v)
                if reduced:
                    boundaries.put(apply(cols, reduced))
        sizes.append(len(fixed.piv))
        ranks.append(len(boundaries.piv))
    actual = [sizes[k] - ranks[k] - (ranks[k - 1] if k else 0) for k in range(3)]
    assert actual[0] == 12 and actual[1] == h15
    return sizes, ranks, actual
