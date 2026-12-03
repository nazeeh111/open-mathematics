// Recover the full swap antichains of a single completed history, then
// compute the longest inclusion chain among their strict event heads.
int actualRank() const {
    std::array<unsigned, 8> last{};
    std::array<unsigned, 28> pred{};
    for (int i = 0; i < length; ++i) {
        int support = word[i].support;
        for (int m=support; m; m &= m-1) pred[i] |= last[__builtin_ctz((unsigned)m)];
        for (int m=support; m; m &= m-1) last[__builtin_ctz((unsigned)m)] = pred[i] | (1U << i);
    }
    std::vector<unsigned> heads;
    auto collect = [&](auto &&self, int free, unsigned chosen, unsigned below) -> void {
        if (!free) { heads.push_back(below); return; }
        const int man = free & -free;
        for (int i=0; i<length; ++i) {
            int s = word[i].support;
            if (word[i].n != 2 || !(s & man) || (s & ~free)) continue;
            if ((below & (1U<<i)) || (pred[i] & chosen)) continue;
            self(self, free ^ s, chosen | (1U<<i), below | pred[i]);
        }
    };
    collect(collect, 255, 0, 0);
    std::sort(heads.begin(), heads.end());
    std::vector<int> depth(heads.size(), 0);
    int rank = -1;
    for (size_t i=0; i<heads.size(); ++i) {
        for (size_t j=0; j<i; ++j)
            if ((heads[j] & ~heads[i]) == 0) depth[i] = std::max(depth[i], depth[j]+1);
        rank = std::max(rank, depth[i]);
    }
    return rank;
}
