// Commute the four pending swaps to the start of the remaining history.
// Future moves stay within strongly connected components of the fresh-pair graph.
bool enoughReachablePairs(const State &state, const Pairs &pending, int stepsLeft) const {
    State after = state;
    for (int pair : pending) apply(after, swaps[pair]);
    unsigned fresh[8]{}, reach[8]{};
    for (int i=0; i<8; ++i) {
        for (int j=0; j<8; ++j)
            if (!(after.seen[i] & (1 << after.partner[j]))) fresh[i] |= 1U << j;
        reach[i] = fresh[i] | (1U << i);
    }
    for (int k=0; k<8; ++k)
        for (int i=0; i<8; ++i)
            if (reach[i] & (1U << k)) reach[i] |= reach[k];

    int room = 0, attainablePairs = 0;
    for (int i=0; i<8; ++i) {
        unsigned internal = fresh[i];
        for (int j=0; j<8; ++j)
            if (!(reach[j] & (1U << i))) internal &= ~(1U << j);
        const int capacity = __builtin_popcount(internal);
        room += std::min(stepsLeft, capacity);
        attainablePairs += __builtin_popcount((unsigned)after.seen[i]) + capacity;
    }
    return room >= 4*stepsLeft && attainablePairs >= 60;
}
