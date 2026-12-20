// Exact enumeration of one more matching on a specified binary image.
// C++17, standard library only. See third.py and the proof in paper.tex.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using U = std::uint64_t;
using Layer = std::vector<std::pair<int, int>>;

// One bit for each possible word, indexed by the word as an integer.
template<int m> struct Image {
    static_assert(0 <= m && m <= 18 && m % 2 == 0);
    static constexpr int blocks = ((1 << m) + 63) / 64;
    std::array<U, blocks> data;
    bool operator==(const Image& b) const { return data == b.data; }
    void insert(unsigned x) { data.at(x / 64) |= U(1) << (x % 64); }
    bool has(unsigned x) const { return (data.at(x / 64) >> (x % 64)) & 1; }
};

// Hash collisions cannot change the result. Cache hits compare the full sets.
template<int m> struct Hash {
    std::size_t operator()(const Image<m>& a) const {
        U h = 0;
        for (U v : a.data) h = (h + v) * UINT64_C(0x9E3779B97F4A7C15);
        h ^= h >> 31;
        h *= UINT64_C(0xBF58476D1CE4E5B9);
        return h ^ (h >> 32);
    }
};

template<int m> std::unordered_map<Image<m>, int, Hash<m>> cache;
std::array<int, 65536> small;

// Mask j has ones exactly at indices with bit j clear.
constexpr U mask[] = {
    UINT64_C(0x5555555555555555), UINT64_C(0x3333333333333333),
    UINT64_C(0x0f0f0f0f0f0f0f0f), UINT64_C(0x00ff00ff00ff00ff),
    UINT64_C(0x0000ffff0000ffff), UINT64_C(0x00000000ffffffff)
};

// Keep the entries with bit j clear and pack them in the low 32 bits.
// After step t each surviving run has twice the preceding length.
U pack(U v, int j) {
    v &= mask[j];
    for (int t = j; t < 5; ++t) v = (v | (v >> (1 << t))) & mask[t + 1];
    return v;
}

// Remove the top bit and bit j. Result c contains the residual words
// for which the two removed bits summed to c. Overlap is set union.
template<int m> using Split = std::array<Image<m - 2>, 3>;

template<int m> void split(const Image<m>& s, int j, Split<m>& a) {
    if constexpr (m <= 6) {
        U x = s.data[0];
        constexpr int h = 1 << (m - 1);
        U p = x & ((U(1) << h) - 1), q = x >> h;
        int r = 1 << j;
        a[0].data[0] = pack(p, j);
        a[1].data[0] = pack((p >> r) | q, j);
        a[2].data[0] = pack(q >> r, j);
    } else {
        constexpr int h = Image<m>::blocks / 2;
        if (j >= 6) {
            // Bit j is constant within a 64-bit block.
            int step = 1 << (j - 6);
            for (int i = 0; i < h / 2; ++i) {
                int k = i + (i / step) * step;
                a[0].data[i] = s.data[k];
                a[1].data[i] = s.data[k + step] | s.data[k + h];
                a[2].data[i] = s.data[k + h + step];
            }
        } else {
            int r = 1 << j;
            for (int i = 0; i < h; i += 2) {
                U p = s.data[i], q = s.data[i + h];
                U u = s.data[i + 1], v = s.data[i + h + 1];
                a[0].data[i / 2] = pack(p, j) | (pack(u, j) << 32);
                a[1].data[i / 2] = pack((p >> r) | q, j) | (pack((u >> r) | v, j) << 32);
                a[2].data[i / 2] = pack(q >> r, j) | (pack(v >> r, j) << 32);
            }
        }
    }
}

// Minimum number of leaves if the next partner may depend on earlier
// pair sums. Every fixed matching is allowed in this relaxation.
template<int m> int lower(const Image<m>& s) {
    if constexpr (m == 0) {
        return int(s.data[0]);
    } else if constexpr (m == 2) {
        U w = s.data[0];
        return int(w & 1) + int((w & 6) != 0) + int(w >> 3);
    } else {
        if constexpr (m == 4) {
            if (small[s.data[0]] >= 0) return small[s.data[0]];
        } else {
            auto it = cache<m>.find(s);
            if (it != cache<m>.end()) return it->second;
        }
        int best = 1 << m;
        for (int j = m - 2; j >= 0; --j) {
            Split<m> a;
            split(s, j, a);
            int v = lower(a[0]) + lower(a[2]);
            if (v < best) best = std::min(best, v + lower(a[1]));
        }
        if constexpr (m == 4) small[s.data[0]] = best;
        else cache<m>.emplace(s, best);
        return best;
    }
}

template<int m> void clear_large_tables() {
    if constexpr (m > 4) {
        if (m > 6 || cache<m>.size() > 600000) cache<m>.clear();
        clear_large_tables<m - 2>();
    }
}

// One set per distinct prefix of the vector of pair sums. Keep identical
// sets in DIFFERENT classes separate. All classes must use the same pairs.
int limit;
Layer row;
const std::vector<int>* input = nullptr;

// Validate every emitted result on the original data. No packed tables,
// memoization or pruning here. The dummy digit records the single idle bit.
int count_directly() {
    static std::array<unsigned, 1 << 18> seen{};
    static unsigned round = 0;
    if (++round == 0) {
        seen.fill(0);
        round = 1;
    }
    int count = 0;
    for (int x : *input) {
        int code = 0;
        for (auto [a, b] : row)
            code = 3 * code + ((x >> (a - 1)) & 1) + ((x >> (b - 1)) & 1);
        count += seen.at(code) != round;
        seen[code] = round;
    }
    return count;
}

template<int m>
void enumerate(const std::vector<Image<m>>& classes, const std::vector<int>& labels) {
    for (int j = m - 2; j >= 0; --j) {
        int count = 0;
        std::vector<Image<m - 2>> next;
        next.reserve(3 * classes.size());
        for (const auto& s : classes) {
            Split<m> a;
            split(s, j, a);
            for (const auto& t : a) {
                int v = lower(t);
                count += v;
                if (v) next.push_back(t);
            }
            if (count > limit) break;
        }
        if (count > limit) continue;
        row.emplace_back(labels[m - 1], labels[j]);
        if constexpr (m == 2) {
            if (count != count_directly()) throw std::runtime_error("direct count failed");
            std::cout << " | " << count;
            for (auto [u, v] : row) std::cout << ' ' << u << ' ' << v;
        } else {
            auto indices = labels;
            indices.pop_back();
            indices.erase(indices.begin() + j);
            enumerate<m - 2>(next, indices);
        }
        row.pop_back();
    }
}

// For odd n, append a dummy zero. Its pair sum records the idle bit.
// Internally the least wire label is the most significant remaining bit.
template<int m>
void run(int n, const std::vector<int>& words) {
    if (m != n + (n % 2)) {
        if constexpr (m > 2) run<m - 2>(n, words);
        else throw std::runtime_error("invalid width");
        return;
    }
    clear_large_tables<m>();
    Image<m> s{};
    for (int x : words) {
        int y = 0;
        for (int i = 0; i < n; ++i) y |= ((x >> i) & 1) << (m - 1 - i);
        s.insert(y);
    }
    int value = lower(s);
    std::cout << value;
    std::vector<int> labels;
    for (int i = m; i > 0; --i) labels.push_back(i);
    if (value <= limit) enumerate<m>({s}, labels);
    std::cout << std::endl;
}

// Direct bit-by-bit check against the packed partition at every width.
template<int m> void control() {
    U seed = 9137;
    for (int r = 0; r < 3; ++r) {
        Image<m> s{};
        for (int x = 0; x < (1 << m); ++x) {
            seed = seed * UINT64_C(6364136223846793005) + 1;
            if ((seed >> 60) < U(1 + 5 * r)) s.insert(x);
        }
        for (int j = 0; j < m - 1; ++j) {
            Split<m> a, expected{};
            split(s, j, a);
            for (int x = 0; x < (1 << m); ++x) if (s.has(x)) {
                int c = (x >> (m - 1)) + ((x >> j) & 1);
                int y = 0;
                for (int i = m - 2; i >= 0; --i) if (i != j)
                    y = 2 * y + ((x >> i) & 1);
                expected[c].insert(y);
            }
            if (a != expected) throw std::runtime_error("partition error");
        }
    }
    if constexpr (m > 2) control<m - 2>();
}
} // namespace

#ifndef D18_MATCHING_LIBRARY
int main() {
    small.fill(-1);
    control<18>();
    int n, count;
    while (std::cin >> n >> limit >> count) {
        if (n < 2 || n > 18 || count <= 0 || count > (1 << n) ||
            limit < 0 || limit > (1 << n))
            throw std::runtime_error("invalid problem");
        std::vector<int> words(count);
        for (int& x : words)
            if (!(std::cin >> x) || x < 0 || x >= (1 << n))
                throw std::runtime_error("invalid word");
        input = &words;
        run<18>(n, words);
        input = nullptr;
    }
    return std::cin.eof() ? 0 : 1;
}
#endif
