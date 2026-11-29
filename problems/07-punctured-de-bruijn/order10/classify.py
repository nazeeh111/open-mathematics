"""Replay an order-ten classification using the Gaal–Golomb class count."""
from math import gcd

N = 1023
Q = N + 1


def field_tables():
    powers = []
    x = 1
    for i in range(N):
        powers.append(x)
        x <<= 1
        if x & Q:
            x ^= 0x409  # x^10 + x^3 + 1
    assert x == 1 and set(powers) == set(range(1, Q))
    logs = {v: i for i, v in enumerate(powers)}
    return powers, logs


def candidates():
    powers, logs = field_tables()

    def power(x, e):
        return powers[logs[x] * e % N] if x else 0

    def trace(x, degree):
        value = 0
        for _ in range(degree):
            value ^= x
            x = power(x, 2)
        assert value in (0, 1)
        return value

    relative = [x ^ power(x, 32) for x in powers]
    for r in range(1, 31):
        yield f"trace power {r}", bytes(trace(power(x, r), 5) for x in relative)
    squares = {i*i % 31 for i in range(1,31)}
    for invert in (False, True):
        yield f"relative Paley {invert}", bytes(
            x != 0 and ((logs[x] // 33 % 31 in squares) == invert or x == 1)
            for x in relative
        )
    for d in range(1, N, 2):
        values = {power(x ^ 1, d) ^ power(x, d) for x in range(Q)}
        if len(values) == Q // 2:
            for b in (0, 1):
                yield f"derivative {d}, offset {b}", bytes(
                    ((x ^ b) in values) ^ (b in values) for x in powers
                )


def pack(bits):
    return int.from_bytes(bytes(sum(bits[i+j] << j for j in range(min(8, N-i)))
                                for i in range(0, N, 8)), 'little')


def ideal(bits):
    v = pack(bits)
    if v.bit_count() != Q // 2:
        return False
    mask = (1 << N) - 1
    return all((v ^ (((v << t) & mask) | (v >> (N-t)))).bit_count() == Q // 2
               for t in range(1, N//2+1))


def check_windows(bits):
    words = {}
    w = 0
    for bit in bits[-10:]:
        w = (2*w + bit) % Q
    for bit in bits:
        if w == 0 or w in words:
            return False
        words[w] = bit
        w = (2*w + bit) % Q
    assert len(words) == N
    taps = sum(words[1 << i] << i for i in range(10))
    assert all((w & taps).bit_count() % 2 == bit for w, bit in words.items())
    return True


def main():
    seen = set()
    units = [u for u in range(1, N) if gcd(u,N) == 1]
    classes = survivors = 0
    for name, bits in candidates():
        if bits in seen:
            continue
        seen.add(bits)
        if not ideal(bits):
            continue
        assert all(bits[2*i % N] == b for i,b in enumerate(bits))
        orbit = {bytes(bits[i*u % N] for i in range(N)) for u in units}
        assert not ((orbit - {bits}) & seen)
        seen.update(orbit)
        hits = sum(check_windows(v) for v in orbit)
        classes += 1
        survivors += hits
        print(f"{name}: {len(orbit)} distinct decimations, {hits} punctured")
    print(f"{classes} affine classes; {survivors} punctured cycles")
    assert classes == 10 and survivors == 60


if __name__ == '__main__':
    main()
