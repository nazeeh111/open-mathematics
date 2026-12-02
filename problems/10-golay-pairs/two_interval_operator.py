"""Prove full generic interior rank for every positive k by a second finite transfer."""
import json
from two_interval_signs import templates
from two_intervals import selectors

GAP = 15                 # Interior templates at radii 3 and 4.
BAND = 8
HEAD = TAIL = 16
WIDTH = 8                # Two block sides, two radius signs, and two radius parities.


def gf_scale(row, scalar):
    """Two packed bit planes over F4; alpha^2=alpha+1."""
    low, high = row
    if scalar == 1:
        return row
    if scalar == 2:
        return high, low ^ high
    if scalar == 3:
        return low ^ high, low
    raise ValueError(scalar)


def channels(k):
    return [(j, side, p)
            for side, blocks in ((0, [*range(4*k-1), 4*k]),
                                 (1, [*range(1, 4*k), 4*k+1]))
            for j in blocks for p in (0, 1)]


def direct_rank(k):
    """Unsliced polynomial symbol evaluated at alpha, by highest-pivot elimination."""
    pairs = templates(k, GAP)
    block_width = 2*(4*k+2)
    variables = {v:i for i, v in enumerate(channels(k))}
    pivots = {}
    for radial_parity, layer in ((1, pairs[3]), (0, pairs[4])):
        for raw in layer:
            low = high = 0
            bits = raw >> 1  # The constant disappears on differencing successive radius pairs.
            while bits:
                bit = bits & -bits
                bits ^= bit
                offset, column = divmod(bit.bit_length()-1, block_width)
                j, side = divmod(column, 2)
                r = radial_parity + offset-2
                at = 1 << variables[j, side, r%2]
                scalar = (3, 1, 2)[1+r//2]
                if scalar & 1:
                    low ^= at
                if scalar & 2:
                    high ^= at
            while low | high:
                at = 1 << ((low | high).bit_length()-1)
                s = int(bool(low & at)) + 2*bool(high & at)
                if at not in pivots:
                    pivots[at] = gf_scale((low, high), (0, 1, 3, 2)[s])
                    break
                a, b = gf_scale(pivots[at], s)
                low ^= a
                high ^= b
    return len(pivots)


def folded_layers(k):
    """Generate symbolic block-lag differences from the coefficient masks themselves."""
    jmax = 4*k+1
    limit = jmax*GAP
    occ, select = selectors(4*k*GAP+1, GAP)
    colors = [None if not (occ >> i & 1) else (select >> i & 1) for i in range(limit+1)]

    def color(i):
        return colors[i] if 0 <= i <= limit else None

    blocks = {(j, side) for j, side, _ in channels(k)}
    layers = []
    for q in range(2*k+1):
        rows = set()
        for a in (q, jmax-q):
            for lag_side in (1, -1):
                for r in (3, 4):
                    lag = a*GAP+lag_side*r
                    if not 1 <= lag <= limit:
                        continue
                    low = high = 0
                    for q2 in range(max(0,q-BAND), min(2*k,q+BAND)+1):
                        for upper, j in enumerate((q2, jmax-q2)):
                            for side in (0, 1):
                                if (j,side) not in blocks:
                                    continue
                                for rr in range(r-2,r+3):
                                    x = j*GAP + (1-2*side)*rr
                                    c = color(x)
                                    assert c is not None
                                    pos = x+lag
                                    neg = x-lag-4*GAP-2
                                    change = sum(color(z+h)==c for z in (pos,neg)
                                                 for h in (0,2,4*GAP,4*GAP+2))
                                    if change % 2 == 0:
                                        continue
                                    col = 4*upper + 2*side + rr%2
                                    at = 1 << (WIDTH*(q2-q+BAND)+col)
                                    value = (3,1,2)[1+rr//2-r//2]
                                    if value & 1:
                                        low ^= at
                                    if value & 2:
                                        high ^= at
                    if low | high:
                        rows.add((low,high))
        layers.append(tuple(sorted(rows)))
    return tuple(layers)


def step(state, rows, live):
    """Eliminate the leftmost block, checking that all its active columns pivot."""
    pivots = {}
    for low, high in (*state,*rows):
        while low | high:
            at = (low | high) & -(low | high)
            s = int(bool(low & at))+2*bool(high & at)
            if at not in pivots:
                pivots[at] = gf_scale((low,high), (0,1,3,2)[s])
                break
            u, v = gf_scale(pivots[at],s)
            low ^= u
            high ^= v
    keys = sorted((b for b in pivots if b >= 1 << WIDTH), reverse=True)
    assert len(pivots)-len(keys) == live, "a forgotten free column would preclude full rank"
    for idx, at in enumerate(keys):
        for other in keys[idx+1:]:
            low, high = pivots[other]
            s = int(bool(low & at))+2*bool(high & at)
            if s:
                u, v = gf_scale(pivots[at],s)
                pivots[other] = low ^ u, high ^ v
    return tuple((pivots[b][0] >> WIDTH, pivots[b][1] >> WIDTH) for b in keys)


def lives(k):
    n = [0]*(2*k+1)
    for j, _, _ in channels(k):
        n[min(j,4*k+1-j)] += 1
    return n


def check():
    base = {}
    for k in range(1,23):
        assert direct_rank(k) == 16*k
        layers = folded_layers(k)
        live = lives(k)
        state = ()
        for i,row in enumerate(layers):
            state = step(state, row, live[i-BAND] if i >= BAND else 0)
        assert len(state) == sum(live[max(0,len(layers)-BAND):])
        if k in (21,22):
            base[k%2] = layers
    head = base[1][:HEAD]
    middle = {q%4:base[1][q] for q in range(HEAD,HEAD+4)}
    tail = {p:layers[-TAIL:] for p,layers in base.items()}
    for k in range(16,27):
        layers = folded_layers(k)
        assert layers == (*head, *(middle[q%4] for q in range(HEAD,len(layers)-TAIL)),
                          *tail[k%2])
    state = ()
    live = lives(22)
    for q,row in enumerate(head):
        state = step(state,row,live[q-BAND] if q>=BAND else 0)
    seen = {}; terminals = []
    for q in range(HEAD,HEAD+100):
        key = (q%4,state)
        if key in seen:
            return dict(small_direct=list(range(1,23)), first_layer=seen[key],
                        repeat_layer=q, terminal_k=terminals, k_period=(q-seen[key])//2)
        seen[key] = q
        state = step(state,middle[q%4],WIDTH)
        if (q+TAIL)%2==0:
            k=(q+TAIL)//2; final=state
            for row in tail[k%2]:
                final=step(final,row,WIDTH)
            assert len(final)==WIDTH*BAND
            terminals.append(k)
    raise RuntimeError('no completed cycle')


if __name__ == '__main__':
    print(json.dumps(check(),sort_keys=True))
