"""Independent checks of the bilinear encoding and the asymptotic budgets."""
from math import isqrt
import json
from pathlib import Path
import sys

from batch import require


def mul(a, b, k):
    modulus = {3: 0b1011, 8: 0x11b}[k]
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> k:
            a ^= modulus
    return out


def walsh(values):
    step = 1
    row = list(values)
    while step < len(row):
        for start in range(0, len(row), 2*step):
            for i in range(start, start+step):
                a, b = row[i], row[i+step]
                row[i], row[i+step] = a+b, a-b
        step *= 2
    return row


def products():
    counts = {}
    for b in (3, 8):
        q = 1 << b
        table = [mul(x, y, b) for x in range(q) for y in range(q)]
        for x in range(1, q):
            require(len(set(table[x*q:(x+1)*q])) == q, "zero divisor")
        cases = list(range(1, 8)) if b == 3 else [1, 3, 127, 128, 255]
        for a in cases:
            row = walsh([1-2*((y & a).bit_count() & 1) for y in table])
            require(all(abs(c) == q for c in row), "character coefficient")
        counts[str(b)] = dict(entries=q*q, checked_coefficients=len(cases)*q*q)
    return counts


def cosets():
    # Two F8 pairs, one output bit each. A hyperplane on 12 bits
    # projects with total loss at most one. The product in the lemma
    # is at most (1+2^-1)(1+2^-2) < 2.
    n = 12
    cube = 1 << n
    all_inputs = (1 << cube)-1
    targets = [0]*4
    for x in range(cube):
        a = mul(x & 7, (x >> 3) & 7, 3) & 1
        b = mul((x >> 6) & 7, x >> 9, 3) & 1
        targets[a+2*b] |= 1 << x
    masks = [0]*cube
    basis = [all_inputs ^ (all_inputs//((1 << (1 << j))+1)) for j in range(n)]
    lowest = cube
    for c in range(1, cube):
        low = c & -c
        masks[c] = masks[c^low] ^ basis[low.bit_length()-1]
        for side in (masks[c], all_inputs ^ masks[c]):
            for target in targets:
                size = (target & side).bit_count()
                require(size > 0, "missing target on hyperplane")
                lowest = min(lowest, size)
    # A four-bit linear incidence word. One parity equation on the
    # inputs kills all half-subsets of the required size two.
    word = lambda x: (x & 15) ^ ((x >> 4) & 15)
    require(len({word(x) for x in range(256)}) == 16, "surjectivity")
    plane = [x for x in range(256) if x.bit_count() % 2]
    require(len(plane) == 128 and all(word(x).bit_count() != 2 for x in plane),
            "parity did not exclude every half-subset")
    return dict(cosets=2*(cube-1), targets=8*(cube-1), smallest_fiber=lowest,
                excluded_linear_inputs=len(plane))


def scale(r, dimension):
    """Work in logarithms for the padded dimension; never allocate it."""
    N = 1 << (dimension*r)
    H = 1 << r
    u = r//256
    k = ((1 << 16)*N//H) * (16*((H+r-1)//r))
    K = u*k//2048
    a = 2*k+1
    loglog = a.bit_length()-1
    R, B = k*H, H**10
    b = w = 16*H**4  # illustrative envelopes, not sharp constants
    P = (R+B-1)//B
    W = w*(b+B)
    L = 2*u*k
    final = 1 << (((4*u*k-1).bit_length()+1)//2)
    require(4*u*k <= final**2 < 16*u*k, "last power")
    qs = [H**8]
    if dimension == 32:
        qs += [H**13, final]
    else:
        while qs[-1] < final:
            exp = 3*(qs[-1].bit_length()-1)//2
            qs.append(min(1 << exp, final))
    counts = [1+(2*L-1)//(q*q) for q in qs]
    require(counts[-1] == 1, "final winner")
    total = sum(j*q*q for j, q in zip(counts, qs))
    h = (16*total-1).bit_length()
    sizes = [q+q.bit_length()-1+12*h*q+2*q.bit_length()-3 for q in qs]
    U = W+sum(sizes)
    depth = 1+max(U, k+P*b+sum(j*d for j, d in zip([P]+counts, sizes))+b+W)
    shared = [d+8*q-(q+q.bit_length()-1) for q, d in zip(qs, sizes)]
    other = 1+max(W+sum(shared), k+P*b+sum(j*d for j, d in zip([P]+counts, shared))+b+W)
    require(depth <= a and other <= a, "worst-case depth")
    require((16*total) <= (1 << h), "uniform prefix")
    require((K//4-4) * (1 << (30+(dimension//32).bit_length())) >= a*loglog,
            "partition capacity")
    if dimension == 32:
        require((K//4-4) * (1 << 30) >= a*loglog, "paper constant")
    # k <= 2^21 N/r, u <= r/256 give q_final < 512 sqrt(N).
    # The factor 12 h in a single gate matters. In particular, using
    # 1024 sqrt(N) log N for U is too optimistic in these examples.
    require(k*r <= (1 << 21)*N and final < 512*isqrt(N), "final scale")
    require(h <= 2*(N.bit_length()-1) and sum(qs) <= 2*final, "level sums")
    unit = isqrt(N)*(N.bit_length()-1)
    require(W <= unit and sum(sizes) <= 27*sum(qs)*(N.bit_length()-1), "term envelopes")
    require(U+16 < a and U <= (1 << 15)*unit, "width")
    return dict(log_H=r, grid=dimension, h=h, levels=len(qs), width_units_floor=U//unit,
                log_U=U.bit_length()-1, log_k=k.bit_length()-1,
                log_overhead=(depth-1-k).bit_length()-1)


def main():
    result = dict(characters=products(), affine=cosets(),
                  examples=[scale(r, d) for d in (32, 64, 128)
                            for r in (256, 511, 512, 1024)])
    require(any(row["width_units_floor"] > 1024 for row in result["examples"]),
            "missing width control")
    target = Path(__file__).with_suffix(".json")
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if sys.argv[1:] == ["--write"]:
        target.write_text(data)
    require(data == target.read_text(), "record mismatch")
    print(result["characters"], result["affine"], len(result["examples"]))


if __name__ == "__main__":
    main()
