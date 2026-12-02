"""Check the degree-three path comparison against direct cycle recounts."""
from itertools import combinations, product
from triangle_drift import cycle_counts


def test(external_edges, exit_masks):
    # Distinguish the apex 0, triangle vertices 1..3 and exterior vertices 4 onward.
    n = 4 + len(external_edges)
    out = [14, 4, 8, 2] + [1 | (mask << 4) for mask in external_edges]
    for a, exits in enumerate(exit_masks, start=1):
        for s in range(4, n):
            if (exits >> (s - 4)) & 1:
                out[a] |= 1 << s
            else:
                out[s] |= 1 << a
    baseline = sum(cycle_counts(out))
    signed_sum = 0
    for a in range(1, 4):
        changed = out.copy()
        changed[0] ^= 1 << a
        changed[a] ^= 1
        signed_sum += sum(cycle_counts(changed)) - baseline
    assert signed_sum < 0, (out, signed_sum)
    return signed_sum


def main():
    eligible = [m for m in range(8) if m.bit_count() >= 2]
    values = []
    pairs = list(combinations(range(3), 2))
    for mask in range(8):
        external = [0] * 3
        for bit, (u, v) in enumerate(pairs):
            if mask & (1 << bit):
                external[u] |= 1 << v
            else:
                external[v] |= 1 << u
        values.extend(test(external, exits) for exits in product(eligible, repeat=3))
    print("three exterior vertices: instances, largest outgoing sum", len(values), max(values))
    # Six private exits give the disjoint-exit pattern from the strictness proof.
    external = [sum(1 << j for j in range(i+1, 6)) for i in range(6)]
    print("private exits on six exterior vertices:", test(external, (3, 12, 48)))


if __name__ == "__main__":
    main()
