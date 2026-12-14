#include <algorithm>
#include <cstring>
#include <limits>
#include <cstdio>
#include <cstdlib>

namespace {
// A saving of 223 means length 45,863. Emit every word at least this good.
// The manuscript proves the interval bounds and explains the final two arcs.
static_assert(std::numeric_limits<unsigned>::digits >= 32);
constexpr int target = 223;
constexpr int m = 512, T = 9216, base_length = 1 + 5 * (T + 1);
constexpr unsigned all = (1u << 16) - 1;
constexpr int mod(int x) { return static_cast<unsigned>(x) % m; }
constexpr int cost(int r) { return r + (r != 0); }
constexpr bool skipped(int y) { return y < 0 || y >= m; }
constexpr int gate(int x, int d, int r) { return mod(x + r) - d; }
void require(bool condition, const char *message) {
    if (!condition) {
        std::fprintf(stderr, "Unproved case: %s\n", message);
        std::exit(2);
    }
}

// First forbidden homogeneous interval after 'start', for the last partial read.
int bound4(int start, int width, int step, int d4, int r3) {
    int last = -1, run = 0;
    for (int k = start + 1; k <= start + 3 * (width - 1) + 1; ++k) {
        const int cur = skipped(gate(-step * k, d4, r3));
        run = (cur == last) ? run + 1 : 1;
        if (run == width) return k - 1;
        last = cur;
    }
    require(false, "missing constant interval for block 4");
    return -1;
}

// Starting at an input b, a downward move of at most this many positions
// crosses neither the wrap nor the change of read status at d modulo 512.
int room(int b, int d) {
    const int boundary = mod(d);
    return b < boundary ? b : b - boundary;
}

// Tighten a known cap. Each jump covers a run of constant (read3,read4)
// on inputs -step*k. Extra splits can only weaken the bound.
int bound34(int start, int cap, int width, int step, int d3, int r2, int d4, int r3) {
    for (int k = start + 1; k + width - 2 < cap;) {
        const int b3 = mod(r2 - step * k);
        const int y = b3 - d3;
        const int factor = skipped(y) ? 1 : 2;
        const int b4 = mod(factor * y + r3);
        const int more = std::min(room(b3, d3) / step,
                                  room(b4, d4) / (step * factor));
        if (more >= width - 1) return k + width - 2;
        k += more + 1;
    }
    return cap;
}

// The bits of a mask encode which final rotations r4 are allowed.
// Entries killed on an earlier read cannot supply q at the last gate.
using Masks = unsigned[m];
unsigned allowed_before(const Masks &next, int y) {
    if (skipped(y)) return next[mod(y)];
    return (y & 8) ? next[mod(2*y)] : all;
}

bool list_words = false;
long long pairs4, triples, quadruples, survivors, pairs2, witnesses, shorter;
void report(int d1, int r1, int d2, int r2, int d3, int r3, int d4, int r4) {
    int length = base_length - d1 - d2 - d3 - d4
                 + cost(r1) + cost(r2) + cost(r3) + cost(r4);
    require(length <= base_length - target, "length accounting");
    ++witnesses;
    if (length < base_length - target) ++shorter;
    if (list_words) {
        auto block = [](int d, int r) {
            std::printf(" %d", T - d);
            if (r) std::printf(" %d", r);
        };
        std::printf("0");
        block(d1, r1);
        block(d2, r2);
        block(d3, r3);
        block(d4, r4);
        std::printf(" %d\n", T);
    }
}
int min_d2 = m, min_delta = m;
void finish(int need, int cap2, int d3, int r2, int d4, int r3) {
    ++survivors;
    require(need > cap2, "first saving may be nonpositive");
    min_delta = std::min(min_delta, need - cap2);

    // A constant interval [k,k+15] in the doubled tail with k+15 <= need
    // forces d2 >= k. Search from the right for the strongest such bound.
    int low = -217;
    int prev = -1, run = 0;
    for (int k = need; k >= 1; --k) {
        const int y = gate(-2*k, d3, r2);
        const int h = 2 * skipped(y) + skipped(gate(skipped(y) ? y : 2*y, d4, r3));
        run = (h == prev) ? run + 1 : 1;
        if (run == 16) { low = k; break; }
        prev = h;
    }
    require(low > 0 && d3 > 0 && d4 > 0, "zero or negative saving on a later block");
    min_d2 = std::min(min_d2, low);

    Masks at4, at3, at2;
    for (int x = 0; x < m; ++x) at4[x] = (0xff00ff00u >> (x % 16)) & all;
    for (int x = 0; x < m; ++x) at3[x] = allowed_before(at4, gate(x, d4, r3));
    for (int x = 0; x < m; ++x) at2[x] = allowed_before(at3, gate(x, d3, r2));

    for (int d2 = low; d2 <= cap2; ++d2) {
        ++pairs2;
        // The rotated suffix from E1 occupies [0,r1) and [m-(d1-r1),m).
        // tails[k] permits exactly those final rotations compatible with the
        // last k positions. Once empty it cannot admit any longer tail.
        const int minimum = need - d2;
        unsigned tails[226];
        tails[0] = all;
        int limit = 0;
        while (limit < 225) {
            int k = limit + 1;
            tails[k] = tails[limit] & allowed_before(at2, m - k - d2);
            if (!tails[k]) break;
            ++limit;
        }
        if (limit < minimum) continue;

        // Intersect over every translate of the 8 required residues modulo 32.
        unsigned residue[32];
        std::fill_n(residue, 32, all);
        for (int x = 0; x < m; ++x)
            residue[x % 32] &= allowed_before(at2, x - d2);

        unsigned prefix = all;
        for (int r1 = 0; r1 + minimum <= 225 && prefix; ++r1) {
            unsigned mask = prefix & tails[minimum];
            for (int j = 16; j < 32 && mask; j += 2)
                mask &= residue[(j + r1) % 32];
            // No quotient by periodic rotations. Count each actual exponent
            // list, including all longer tails that would improve the length.
            for (int r4 = 0; r4 < 16 && mask; ++r4) {
                unsigned bit = 1u << r4;
                if (!(mask & bit)) continue;
                int k = minimum + (r1 != 0) + cost(r4);
                for (; k <= limit && r1 + k <= 225 && (tails[k] & bit); ++k)
                    report(r1+k, r1, d2, r2, d3, r3, d4, r4);
            }
            prefix &= allowed_before(at2, r1 - d2);
        }
    }
}
} // namespace

int main(int argc, char **argv) {
    list_words = argc == 2 && std::strcmp(argv[1], "--words") == 0;
    if (argc != 1 && !list_words) {
        std::fprintf(stderr, "usage: search [--words]\n");
        return 2;
    }
    // The interval following A2 has a constant 16-run within 106
    // positions. Thus D12 <= A2 + 105 <= 217 + 105 = 322.
    for (int d4 = -127; d4 <= 127; ++d4) for (int r3 = 0; r3 < m; ++r3) {
        const int g4 = d4 - r3;
        const int a3 = bound4(0, 64, 1, d4, r3);
        const int a23 = bound4(a3, 32, 2, d4, r3);
        if (a23 + 105 + g4 - (r3 != 0) < target) continue;
        ++pairs4;
        for (int d3 = a3; d3 >= -189; --d3) {
            const int hi = std::min(m-1, d3 + g4 + 322 - (r3 != 0) - target);
            if (hi < 0) break;
            ++triples;
            for (int r2 = 0; r2 <= hi; ++r2) {
                ++quadruples;
                const int g3 = d3 - r2;
                const int need = target - g3 - g4 + (r2 != 0) + (r3 != 0);
                const int a2 = bound34(0, std::min(217, a23-g3), 32, 1, d3,r2,d4,r3);
                if (a2 + 105 < need) continue;
                const int a12 = bound34(a2, a2 + 105, 16, 2, d3,r2,d4,r3);
                if (a12 >= need) finish(need, a2, d3,r2,d4,r3);
            }
        }
    }
    if (!list_words) {
        std::printf("Length <= %d\n", base_length - target);
        std::printf("Pairs %lld, triples %lld, quadruples %lld\n", pairs4, triples, quadruples);
        std::printf("After interval tests %lld, extensions by d2 %lld\n", survivors, pairs2);
        std::printf("Minimum d2 bound %d, minimum need - cap2 %d\n", min_d2, min_delta);
        std::printf("Shorter %lld, at cutoff %lld\n", shorter, witnesses - shorter);
    }
    return shorter || !witnesses ? 1 : 0;
}
