"""Test simultaneous window relabelings without local commutation constraints."""
from collections import Counter
from escape15 import DEGREE, N, field, switch_graph


def has_all_windows(bits):
    word = format(bits, f'0{N}b')[::-1]
    seen = bytearray(N+1)
    window = int(word[:DEGREE-1], 2)
    for bit in word[DEGREE-1:] + word[:DEGREE-1]:
        window = ((window << 1) & N) + (bit == '1')
        if not window or seen[window]:
            return False
        seen[window] = 1
    return True


def is_ideal(bits):
    full = (1 << N)-1
    for lag in range(1, N//2+1):
        shifted = ((bits << lag) & full) | (bits >> (N-lag))
        if (bits ^ shifted).bit_count() != (N+1)//2:
            return False
    return True


def main():
    powers, logs, squares = field()
    traces, _, _, blocks = switch_graph(powers, logs, squares)
    baseline = sum(traces[x] << i for i,x in enumerate(powers))
    small = [b for b in blocks[1:] if b.bit_count() < 32*DEGREE]
    large = [b for b in blocks[1:] if b.bit_count() == 32*DEGREE]
    assert len(small) == 4 and len(large) == 67
    unions = [0]
    for b in small:
        unions += [s | b for s in unions]
    counts = Counter()
    hits = []
    for s in unions:
        for b in [0, *large]:
            switch = s | b
            bits = baseline ^ switch
            assert bits.bit_count() == (N+1)//2
            window, ideal = has_all_windows(bits), is_ideal(bits)
            counts[window, ideal] += 1
            if window or ideal:
                hits.append((switch.bit_count(), window, ideal))
    print("one full-length orbit or fewer, (window, ideal):",sorted(counts.items()))
    print("hits (changed bits, window, ideal):",sorted(hits))


if __name__ == '__main__':
    main()
