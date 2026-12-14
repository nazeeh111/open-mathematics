// Independent scalar audit. No bit masks, cyclic jump lengths, or residue aggregation.
#include <algorithm>
#include <cstdio>
#include <cstdlib>

constexpr int M = 512;
constexpr int target=223;
long long suffixes = 0, extensions = 0, tuples = 0;
int delta[5], rot[5];  // indexed by block number

inline int positive(int n) { return (n + 4*M) % M; }
inline bool reads(int y) { return 0 <= y && y < M; }
int history(int first, int z) {
    int code = 0;
    for (int j = first; j <= 4; ++j) {
        z = positive(z + rot[j-1]) - delta[j];
        code = 2*code + reads(z);
        if (reads(z)) z *= 2;
    }
    return code;
}

template<class Get> int limit(int start, int stride, int width, Get get) {
    int previous = -1, count = 0;
    for (int i = start + 1; i <= 512; ++i) {
        int h = get(-stride*i);
        count = (previous == h) ? count + 1 : 1;
        if (count == width) return i - 1;
        previous = h;
    }
    std::abort();
}

// Returns a residue after E4, or -1 if a previous test killed the trajectory.
int outer(int x) {
    for (int j = 2; j <= 4; ++j) {
        x = positive(x + (j == 2 ? 0 : rot[j-1])) - delta[j];
        if (reads(x)) {
            if ((x % 16) < 8) return -1;
            x *= 2;
        }
    }
    return positive(x);
}

void check(int need, int a2, int a12) {
    ++suffixes;
    if (need <= a2 || delta[3] <= 0 || delta[4] <= 0) std::abort();
    int lower = 0;
    for (int k = 1; k + 15 <= need; ++k) {
        int j = 1;
        while (j < 16 && history(3,-2*k) == history(3,-2*(k+j))) ++j;
        if (j == 16) lower = k;
    }
    if (!lower) std::abort();
    for (int d2 = lower; d2 <= a2; ++d2) {
        delta[2] = d2;
        ++extensions;
        int image[M];
        for (int x = 0; x < M; ++x) image[x] = outer(x);
        for (int r1 = 0; r1 + need - d2 <= 225; ++r1) for (int r4 = 0; r4 < 16 && r4 + need <= a12; ++r4) {
            rot[4] = r4;
            int w = need + (r1 != 0) + r4 + (r4 != 0);
            int d1 = w + r1 - d2;
            if (w > a12 || d1 > 225) continue;
            auto fails = [&](int x) {
                int y = image[positive(x + r1)];
                return y != -1 && (y + r4) % 16 < 8;
            };
            bool okay = true;
            for (int x = M-d1; x < M && okay; ++x) okay = !fails(x);
            for (int x = 16; x < M && okay; x += 32)
                for (int j = 0; j < 16 && okay; j += 2) okay = !fails(x+j);
            // At the length cutoff d1 is minimal. If increasing d1 by one
            // preserves avoidance, the claimed minimum is false. A longer
            // tail contains this one, so no other improvement can be missed.
            if (okay) {
                if (d1 < 225 && !fails(M-d1-1)) {
                    std::fprintf(stderr,"shorter word with d1=%d\n", d1+1);
                    std::exit(1);
                }
                ++tuples;
                std::printf("0 %d", 9216-d1);
                if (r1) std::printf(" %d", r1);
                for (int i = 2; i <= 4; ++i) {
                    std::printf(" %d", 9216-delta[i]);
                    if (rot[i]) std::printf(" %d", rot[i]);
                }
                std::puts(" 9216");
            }
        }
    }
}

int main() {
    for (int d4 = 127; d4 >= -127; --d4) for (int r3 = 0; r3 < M; ++r3) {
        delta[4] = d4; rot[3] = r3;
        auto h4 = [](int x) { return history(4,x); };
        int a3 = limit(0,1,64,h4);
        int a23 = limit(a3,2,32,h4);
        int need3 = target - d4 + r3 + (r3 > 0);
        if (a23 + 105 < need3) continue;
        for (int d3 = -189; d3 <= a3; ++d3) {
            if (322 + d3 < need3) continue;
            delta[3] = d3; rot[2] = 0;
            int status[M];
            for (int x = 0; x < M; ++x) status[x] = history(3,x);
            for (int r2 = 0; r2 < M; ++r2) {
                int need = need3 - d3 + r2 + (r2 > 0);
                if (need > 322) break;
                rot[2] = r2;
                auto h34 = [&](int x) { return status[positive(x+r2)]; };
                int a2 = limit(0,1,32,h34);
                if (a2 > 217 || a2 + d3 - r2 > a23) std::abort();
                if (a2 + 105 < need) continue;
                int a12 = limit(a2,2,16,h34);
                if (a12 > a2 + 105) std::abort();
                if (a12 >= need) check(need,a2,a12);
            }
        }
    }
    std::fprintf(stderr, "target %d, suffixes %lld, extensions %lld, passing tuples %lld\n",
                target, suffixes, extensions, tuples);
    return tuples == 0;
}
