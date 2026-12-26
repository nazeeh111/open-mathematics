#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

// Records are labelled rotations. All masks are indexed from zero.
// Vertex masks fit in 32 bits, edge and triangle masks in 64 bits.
namespace disks {
using Sites = std::uint32_t;
using Bits = std::uint64_t;
using std::array;
using std::vector;
using std::popcount;
constexpr int limit = 21;
constexpr int max_faces = 2 * limit - 4;
constexpr int max_edges = 3 * limit - 6;

inline void require(bool ok, const char *detail) {
    if (!ok) throw std::runtime_error(detail);
}
constexpr Sites site(int i) { return Sites{1} << i; }
constexpr Bits bit(int i) { return Bits{1} << i; }

template<class T> int take(T &mask) {
    int i = std::countr_zero(mask);
    mask &= mask - 1;
    return i;
}

struct PlanarInput {
    unsigned char buffer[65536];
    std::size_t next = 0, size = 0;

    int get() {
        if (next == size) {
            size = std::fread(buffer, 1, sizeof buffer, stdin);
            next = 0;
            if (!size) {
                require(std::feof(stdin) && !std::ferror(stdin), "input error");
                return EOF;
            }
        }
        return buffer[next++];
    }
    void header() {
        for (char c : std::string(">>planar_code<<"))
            require(get() == c, "planar code header");
    }
};

struct Sphere {
    int n;
    Sites all, four;
    Sites neighbors[limit];
    int degree[limit];
    int rotation[limit][limit];

    // Use only on a prime sphere from plantri -c4. No long-integer format.
    void row(int v, int d, Sites mask) {
        require(popcount(mask) == d && d >= 4 && !(mask & site(v)), "bad link");
        degree[v] = d;
        neighbors[v] = mask;
        if (d == 4) four |= site(v);
    }
    bool read(PlanarInput &in, int order) {
        int size = in.get();
        if (size == EOF) return false;
        require(size == order && size >= 6 && size <= limit, "unexpected order");
        n = size;
        all = site(n) - 1;
        four = 0;
        int sum = 0;
        for (int i = 0; i < n; ++i) {
            int d = 0;
            Sites mask = 0;
            for (int c = in.get(); c; c = in.get()) {
                require(c > 0 && c <= n && d < n, "bad or truncated planar code");
                int x = c - 1;
                rotation[i][d++] = x;
                mask |= site(x);
            }
            row(i, d, mask);
            sum += d;
        }
        require(sum == 6 * n - 12, "edge count");
        return true;
    }
    void parse(const std::string &s) {
        n = 1 + (int) std::count(s.begin(), s.end(), ',');
        require(n >= 6 && n <= limit, "rotation size");
        all = site(n) - 1;
        four = 0;
        std::size_t j = 0;
        for (int i = 0; i < n; ++i) {
            int d = 0;
            Sites mask = 0;
            while (j < s.size() && s[j] != ',') {
                int x = s[j++] - 'a';
                require(x >= 0 && x < n && d < n, "invalid rotation");
                rotation[i][d++] = x;
                mask |= site(x);
            }
            row(i, d, mask);
            ++j;
        }
        for (int i = 0; i < n; ++i) {
            for (int k = 0; k < degree[i]; ++k) {
                int x = rotation[i][k], y = rotation[i][(k + 1) % degree[i]];
                require((neighbors[x] & site(i)) && (neighbors[x] & site(y)), "bad rotation");
            }
        }
    }
    std::string code() const {
        std::string s;
        for (int i = 0; i < n; ++i) {
            if (i) s += ',';
            for (int j = 0; j < degree[i]; ++j) s += char('a' + rotation[i][j]);
        }
        return s;
    }
    bool independent(Sites a) const {
        while (a) {
            int i = take(a);
            if (a & neighbors[i]) return false;
        }
        return true;
    }
    vector<array<int, 3>> triangles() const {
        vector<array<int, 3>> f;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < degree[i]; ++j) {
                int u = rotation[i][j], v = rotation[i][(j + 1) % degree[i]];
                if (i < u && i < v) f.push_back({i, u, v});
            }
        }
        require((int) f.size() == 2 * n - 4, "triangle count");
        return f;
    }
};

} // namespace disks
