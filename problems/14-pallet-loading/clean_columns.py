"""Certificates using the heights of vacant columns on sufficiently wide pallets.

A binary record consists of equal-width nonnegative integers. Only the
replay helper expands physical columns. The verifier uses sparse arithmetic.
"""

from math import gcd, isqrt


def threshold(H, a, b, K):
    """Sufficient width for the clean horizontal-residue condition."""
    P = a * b
    q = H // P
    B = q + 1 + isqrt(2 * (q + 1) * K - 1) + 1
    return (4 * B + 3) * (K + 1) * P


def _signed(x, m):
    i = x % m
    return min(2 * i, 2 * (m-i) - 1)


def _value(r):
    return r // 2 if r % 2 == 0 else -(r + 1) // 2


def encode(a, b, K, clusters):
    """Encode ordered pairs of (start modulo P, list of positive deficits)."""
    k = (2 * K).bit_length()
    words = [len(clusters)]
    for start, deficits in clusters:
        words.extend((_signed(start, a), _signed(start, b), len(deficits), *deficits))
    if any(type(z) is not int or z < 0 or z.bit_length() > k for z in words):
        raise ValueError("out-of-range field")
    return "".join(format(z, "0" + str(k) + "b") for z in words)


def _parse(a, b, K, word):
    k = (2 * K).bit_length()
    if (type(word) is not str or not word or len(word) % k
            or len(word) // k > 1 + 4 * K or any(c not in "01" for c in word)):
        return None
    fields = [int(word[i:i+k], 2) for i in range(0, len(word), k)]
    count = fields[0]
    if not 1 <= count <= (len(fields) - 1) // 4:
        return None
    pos = 1
    spent = 0
    clusters = []
    for _ in range(count):
        if pos + 3 > len(fields):
            return None
        ra, rb, d = fields[pos:pos+3]
        pos += 3
        if max(ra, rb) > 2*K or not 1 <= d < a or d > len(fields) - pos:
            return None
        u, v = _value(ra) % a, _value(rb) % b
        if _signed(u, a) != ra or _signed(v, b) != rb:
            return None
        x = u + a * ((v-u) * pow(a, -1, b) % b)
        z = fields[pos:pos+d]
        pos += d
        if not all(z):
            return None
        spent += sum(z)
        if spent > K:
            return None
        clusters.append((x, z))
    return clusters if spent == K and pos == len(fields) else None


def _decode(W, H, a, b, n, word, replay=False):
    P = a * b
    K = W * H - n * P
    if K <= 0 or a < 2 or a >= b or gcd(a, b) != 1 or W < threshold(H, a, b, K):
        return None
    clusters = _parse(a, b, K, word)
    if clusters is None:
        return None
    widths = (a, b)
    seam = {}
    for m in widths:
        used = {(x + i) % m for x, z in clusters for i in range(len(z))}
        if len(used) == m:
            return None
        s = 0
        while s in used:
            s += 1
        seam[m] = s

    def height(multiplicity):
        return sum((P // m) * count for (m, i), count in multiplicity.items())

    inv = {m: pow(P // m, -1, m) for m in widths}
    wall = {(m, 0): H * inv[m] % m for m in widths}
    if height(wall) > H or (H - height(wall)) % P:
        return None
    keep = wall.copy()
    wall[b, 0] += (H - height(wall)) // a
    final = {(m, W % m): H * inv[m] % m for m in widths}
    frames = []
    for x, z in clusters:
        left = keep.copy()
        for i, v in enumerate(z + [0]):
            delta = v - (z[i - 1] if i else 0)
            diff = delta
            for m in widths:
                key = (m, (x + i) % m)
                e = left.get(key, 0)
                s = (e - inv[m] * delta) % m
                keep[key] = s
                diff -= (P // m) * (e - s)
            if diff % P:
                return None
            key = (b, (x + i) % b)
            left[key] = left.get(key, 0) + max(diff, 0) // a
            keep[key] += max(-diff, 0) // a
        missing = H - height(left)
        if missing < 0 or missing % P or height(keep) != height(left):
            return None
        left[b, x % b] += missing // a
        keep[b, x % b] += missing // a
        if replay:
            frames.append((x, z, left, keep))
        keep = {(m, i): value % m for (m, i), value in keep.items() if value % m}
    if keep != {key: val for key, val in final.items() if val}:
        return None
    final[b, W % b] += (H - height(final)) // a
    return seam, wall, frames, final


def verify(A, B, u, v, n, word):
    """Certify the five original integers, using the longer pallet axis first."""
    if any(type(z) is not int or z <= 0 for z in (A, B, u, v, n)):
        return False
    g = gcd(u, v)
    a, b = sorted((u // g, v // g))
    W, H = sorted((A // g, B // g), reverse=True)
    return _decode(W, H, a, b, n, word) is not None
