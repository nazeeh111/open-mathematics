// An exhaustive lower bound for m = 128, T = 1024, D = 1152.
// Each set bit r denotes a rotation by r before the last active gate
// that could still avoid q. Dropping outer trajectories only helps avoidance.
#include <cstdio>

namespace {
constexpr int m = 128;
constexpr int lost = m;
constexpr unsigned all = 65535;
int image(int x, int d) {
    const int y = x - d;
    if (y < 0 || y >= m) return (y + m) % m;
    return (y & 8) ? 2 * y % m : lost;
}

unsigned allowed(int x) {
    if (x == lost) return all;
    unsigned mask = 0;
    for (int r = 0; r < 16; ++r)
        if ((x + r) & 8) mask |= 1u << r;
    return mask;
}

bool core(int x) { return x % 32 >= 16 && x % 2 == 0; }
} // namespace

int main() {
    // One expensive gate cannot work because every anchor is present.
    // Verify a common subset after any first expensive gate.
    unsigned two = all;
    for (int x = 0; x < m; ++x) if (core(x)) two &= allowed(x);
    if (two) return 1;
    unsigned last[2*m-1][m];
    for (int d = 1-m; d < m; ++d) {
        bool seen[m+1] = {};
        for (int x = 0; x < m; ++x) {
            int y = image(x, d);
            seen[y] = true;
            last[d+m-1][x] = allowed(y);
        }
        for (int x = 0; x < m; ++x) if (core(x) && !seen[x]) return 1;
    }

    long long tested = 0;
    for (int r1 = 0; r1 < 32; ++r1) {  // the starting subset has period 32
        for (int d2 = 1-m; d2 < m; ++d2) {
            int after[m], n = 0;
            unsigned three = all;
            for (int x = 0; x < m; ++x) if (core(x)) {
                int y = image((x+r1) % m, d2);
                if (y != lost) after[n++] = y;
                three &= allowed(y);
            }
            if (three) return 1;
            for (int r2 = 0; r2 < m; ++r2) {
                int shifted[m];
                for (int i = 0; i < n; ++i) shifted[i] = (after[i]+r2) % m;
                for (const auto &row : last) {
                    unsigned four = all;
                    for (int i = 0; i < n && four; ++i) four &= row[shifted[i]];
                    if (four) return 1;
                    ++tested;
                }
            }
        }
    }
    std::printf("m=128: all %lld schedules exclude every final rotation\n", tested);
    std::puts("Through four expensive blocks the guard pair survives.");
    return 0;
}
