// Test whether a block of changed men contains a third full cut,
// in addition to its initial and terminal pending swap sets.
bool hasIntermediateCut(int base, int length, const Pairs &fresh, int pairs,
                        int actors) const {
    if (pairs == 2 && length == base + 2) return false;
    std::array<unsigned, 32> predecessors{};
    std::array<unsigned, 8> past{};
    std::array<int, 32> supports{};
    const int internalEnd = length - base;
    const int n = internalEnd + pairs;
    for (int i = 0; i < n; ++i) {
        const int support = i < internalEnd ? word[base+i].support : fresh[i-internalEnd];
        supports[i] = support;
        unsigned pred = 0;
        for (int m = support; m; m &= m-1) pred |= past[__builtin_ctz(static_cast<unsigned>(m))];
        predecessors[i] = pred;
        for (int m = support; m; m &= m-1)
            past[__builtin_ctz(static_cast<unsigned>(m))] = pred | (1U << i);
    }
    const unsigned first = (1U << pairs) - 1;
    const unsigned last = first << internalEnd;
    auto extend = [&](auto &&self, int free, unsigned chosen, unsigned below) -> bool {
        if (!free) return chosen != first && chosen != last;
        const int man = free & -free;
        for (int i = 0; i < n; ++i) {
            const int s = supports[i];
            if (!(s & man) || (s & ~free) || __builtin_popcount(static_cast<unsigned>(s)) != 2) continue;
            if ((below & (1U << i)) || (predecessors[i] & chosen)) continue;
            if (self(self, free ^ s, chosen | (1U << i), below | predecessors[i])) return true;
        }
        return false;
    };
    return extend(extend, actors, 0, 0);
}
