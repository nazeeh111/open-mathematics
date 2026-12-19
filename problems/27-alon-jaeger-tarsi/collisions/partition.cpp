// The partition of ten positions. Only incidence in PG(2,5) is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Point = std::array<int,3>;
using Mask = std::uint32_t;
Point points[31];
Mask on_line[31], through[31], join[31][31];
int selected[10] = {0,1,2,3};
int line_count[31], multiplicity[31];
int ranks[1024], accepted[1024];
std::vector<std::array<int,3>> partitions;
std::uint64_t checked = 0;

int first(Mask s) {
    return __builtin_ctz(s);
}
void prepare() {
    // The first four points form the normalized projective frame.
    int i = 0;
    for (int x = 0; x < 125; ++x) {
        int a = x%5, b = x/5%5, c = x/25;
        if ((a ? a : b ? b : c) == 1) points[i++] = {a,b,c};
    }
    if (i != 31) throw std::logic_error("plane size");
    Point frame[] = {{1,0,0}, {0,1,0}, {0,0,1}, {1,1,1}};
    for (i = 0; i < 4; ++i) {
        auto it = std::find(points+i, points+31, frame[i]);
        if (it == points+31) throw std::logic_error("frame");
        std::swap(points[i], *it);
    }
    for (int l = 0; l < 31; ++l) for (i = 0; i < 31; ++i) {
        int dot = 0;
        for (int k = 0; k < 3; ++k) dot += points[l][k] * points[i][k];
        if (dot%5 == 0) {
            on_line[l] |= 1u << i;
            through[i] |= 1u << l;
        }
    }
    for (i = 0; i < 31; ++i) for (int j = 0; j < 31; ++j) {
        if (i != j) join[i][j] = on_line[first(through[i] & through[j])];
    }
    // The part containing position zero is first. Order the other two masks.
    for (int a = 1; a < 1024; a += 2) if (__builtin_popcount(a) >= 2) {
        int d = 1023 ^ a;
        for (int b = d; b; b = (b-1)&d) {
            int c = d ^ b;
            if (b < c && __builtin_popcount(b) >= 2 && __builtin_popcount(c) >= 2)
                partitions.push_back({a,b,c});
        }
    }
    if (partitions.size() != 6825) throw std::logic_error("partitions");
}

int rank_of(int s) {
    if (!s) return 0;
    int& rank = ranks[s];
    if (rank >= 0) return rank;
    int a = selected[first(s)];
    while (s && selected[first(s)] == a) s &= s-1;
    if (!s) return rank = 1;
    Mask line = join[a][selected[first(s)]];
    for (; s; s &= s-1) {
        if (!(line & (1u << selected[first(s)]))) return rank = 3;
    }
    return rank = 2;
}

// A position is a coloop exactly when deleting it lowers the rank.
bool good(int s) {
    if (accepted[s] < 0) {
        int r = rank_of(s);
        accepted[s] = __builtin_popcount(s) > r;
        for (int t = s; t && accepted[s]; t &= t-1)
            if (rank_of(s ^ (t & -t)) < r) accepted[s] = 0;
    }
    return accepted[s] == 1;
}
void test() {
    ++checked;
    std::fill(ranks, ranks+1024, -1);
    std::fill(accepted, accepted+1024, -1);
    for (const auto& p : partitions)
        if (good(p[0]) && good(p[1]) && good(p[2])) return;
    for (int a : selected) std::cerr << a << " ";
    throw std::logic_error("partition not found");
}
void add(int a, int change) {
    for (Mask s = through[a]; s; s &= s-1) line_count[first(s)] += change;
    multiplicity[a] += change;
}
bool allowed(int a) {
    if (multiplicity[a] >= 3) return false;
    for (Mask s = through[a]; s; s &= s-1)
        if (line_count[first(s)] >= 5) return false;
    return true;
}
void extend(int pos, int low) {
    if (pos == 10) {
        test();
        return;
    }
    for (int a = low; a < 31; ++a) if (allowed(a)) {
        selected[pos] = a;
        add(a,1);
        extend(pos+1,a);
        add(a,-1);
    }
}
}
int main() {
    prepare();
    for (int j = 0; j < 4; ++j) add(j,1);
    extend(4,0);
    std::cout << partitions.size() << " partitions, " << checked << " frame completions\n";
    if (checked != 1608309) throw std::logic_error("unexpected total");
}
