// Find a finite false positive of four-endpoint order propagation.
// Recheck the printed bit string with closure.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Quad = std::array<int, 4>;
struct Edge { int a, b, side, label; };
constexpr Mask bit(int i) { return Mask{1} << i; }
constexpr int invalid = 1 << 12;

int relation(int i, int j) { return 1 << (3*i + j - (j > i)); }

std::array<int, 4096> make_table() {
    const Quad orders[] = {{0,1,2,3},{2,3,0,1},{0,2,3,1},{2,0,1,3}};
    std::array<int, 4096> table;
    for (int known=0; known<4096; ++known) {
        int common = 4095;
        for (const auto& order : orders) {
            int mask = 0;
            for (int i=0; i<4; ++i)
                for (int j=i+1; j<4; ++j) mask |= relation(order[i],order[j]);
            if ((known & mask) == known) common &= mask;
        }
        table[known] = common == 4095 ? invalid : common;
    }
    return table;
}

bool propagate(std::vector<Mask>& reach, const std::vector<Quad>& constraints) {
    static const auto table = make_table();
    int size = reach.size();
    for (;;) {
        for (int k=0; k<size; ++k)
            for (int i=0; i<size; ++i)
                if (reach[i] & bit(k)) reach[i] |= reach[k];
        for (int i=0; i<size; ++i)
            if (reach[i] & bit(i)) return false;
        bool changed = false;
        for (const auto& p : constraints) {
            int known = 0;
            for (int i=0; i<4; ++i)
                for (int j=0; j<4; ++j)
                    if (i != j && (reach[p[i]] & bit(p[j]))) known |= relation(i,j);
            int common = table[known];
            if (common == invalid) return false;
            if (known == common) continue;
            changed = true;
            for (int i=0; i<4; ++i)
                for (int j=0; j<4; ++j)
                    if (i != j && (common & relation(i,j))) reach[p[i]] |= bit(p[j]);
        }
        if (!changed) return true;
    }
}

// For each unresolved comparison, try both directions and retain every common
// consequence of the surviving closures. Re-test until no new fact is learned.
bool split_close(std::vector<Mask>& reach, const std::vector<Quad>& constraints) {
    const int size = reach.size();
    for (;;) {
        if (!propagate(reach, constraints)) return false;
        const auto previous = reach;
        for (int a=0; a<size; ++a) {
            for (int b=a+1; b<size; ++b) {
                if ((reach[a] & bit(b)) || (reach[b] & bit(a))) continue;
                auto left = reach, right = reach;
                left[a] |= bit(b);
                right[b] |= bit(a);
                bool left_ok = propagate(left, constraints);
                bool right_ok = propagate(right, constraints);
                if (!left_ok && !right_ok) return false;
                for (int v=0; v<size; ++v) {
                    if (!left_ok) reach[v] |= right[v];
                    else if (!right_ok) reach[v] |= left[v];
                    else reach[v] |= left[v] & right[v];
                }
            }
        }
        if (reach == previous) return true;
    }
}

bool extends(const std::vector<Mask>& prior, const std::vector<Quad>& neighbors,
             Mask remaining, Quad open[], int depth[]) {
    if (!remaining) return true;
    Mask todo = remaining;
    while (todo) {
        int v = std::countr_zero(todo);
        todo &= todo-1;
        if (prior[v] & remaining) continue;
        bool ok = true;
        for (int s=0; s<4; ++s) {
            int w = neighbors[v][s];
            if (w>=0 && !(remaining & bit(w)) && open[depth[s]-1][s] != v) ok=false;
        }
        if (!ok) continue;
        for (int s=0; s<4; ++s) {
            int w = neighbors[v][s];
            if (w<0) continue;
            if (remaining & bit(w)) open[depth[s]++][s]=w;
            else --depth[s];
        }
        if (extends(prior, neighbors, remaining ^ bit(v), open, depth)) return true;
        for (int s=0; s<4; ++s) {
            int w = neighbors[v][s];
            if (w<0) continue;
            if (remaining & bit(w)) --depth[s];
            else open[depth[s]++][s]=v;
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    bool probe = std::string(argv[2]) == "--probe";
    if (probe ? (argc != 4 && argc != 6) : argc != 3) return 2;
    std::string bits = probe ? argv[3] : "";
    int n=std::atoi(argv[1]);
    bool exhaustive = std::string(argv[2]) == "all";
    if (exhaustive && (n<1 || n>8)) return 2;
    int trials=exhaustive ? (1 << (3*n-1)) : (probe ? 1 : std::atoi(argv[2]));
    if (n<1 || n>21 || trials<1) return 2;
    if (probe && (bits.size() != static_cast<size_t>(5*n-3) ||
                  bits.find_first_not_of("01") != std::string::npos)) return 2;
    int size=3*n;
    int split_a = argc==6 ? std::atoi(argv[4]) : 0;
    int split_b = argc==6 ? std::atoi(argv[5]) : 0;
    if (argc==6 && (split_a<0 || split_b<0 || split_a>=size || split_b>=size || split_a==split_b))
        return 2;
    std::mt19937 rng(2026);
    std::vector<Edge> edges;
    std::vector<int> east(size,-1), south(size,-1);
    std::vector<Quad> neighbors(size, {-1,-1,-1,-1});
    for (int a=0; a<size; ++a) {
        int r=a/n, c=a%n;
        if (c+1<n) {east[a]=edges.size(); edges.push_back({a,a+1,c%2,0});}
        if (r<2) {south[a]=edges.size(); edges.push_back({a,a+n,2+r,0});}
    }
    for (auto e : edges) {
        neighbors[e.a][e.side]=e.b; neighbors[e.b][e.side]=e.a;
    }
    int passed=0;
    for (int t=0; t<trials; ++t) {
        int index=0;
        for (auto& e : edges) {
            if (e.b == e.a+n || e.a/n == 0) {
                e.label = exhaustive ? ((t >> index)&1) : (rng() & 1);
                ++index;
            }
        }
        for (int a=0; a<2*n; ++a)
            if (a%n+1<n) edges[east[a+n]].label = 1 ^ edges[east[a]].label ^
                edges[south[a]].label ^ edges[south[a+1]].label;
        if (probe) {
            for (unsigned j=0; j<edges.size(); ++j) edges[j].label = bits[j]-'0';
            for (int a=0; a<2*n; ++a) {
                if (a%n+1<n && !(edges[east[a+n]].label ^ edges[east[a]].label ^
                                  edges[south[a]].label ^ edges[south[a+1]].label)) {
                    std::cout << "Maekawa rejects\n";
                    return 0;
                }
            }
        }
        std::array<std::vector<std::pair<int,int>>,4> sides;
        std::vector<Mask> reach(size), prior(size);
        for (auto e : edges) {
            if (e.label ^ ((e.a/n+e.a%n)%2)) std::swap(e.a,e.b);
            reach[e.a] |= bit(e.b);
            sides[e.side].emplace_back(e.a,e.b);
        }
        std::vector<Quad> pairs;
        for (const auto& side : sides)
            for (int i=0; i<(int)side.size(); ++i)
                for (int j=0; j<i; ++j)
                    pairs.push_back({side[i].first,side[i].second,side[j].first,side[j].second});
        if (!propagate(reach,pairs)) {
            if (probe) { std::cout << "basic closure rejects\n"; return 0; }
            continue;
        }
        if (probe) {
            int base = 0, refined = 0;
            for (Mask row : reach) base += std::popcount(row);
            std::cout << "basic comparisons: " << base << '\n';
            if (!split_close(reach,pairs)) {
                std::cout << "split closure rejects\n";
                return 0;
            }
            for (Mask row : reach) refined += std::popcount(row);
            std::cout << "split closure survives with " << refined << " comparisons\n";
            if (argc==6) {
                for (int k=0; k<2; ++k) {
                    auto branch = reach;
                    branch[split_a] |= bit(split_b);
                    bool survived = split_close(branch,pairs);
                    std::cout << split_a << " < " << split_b << ": "
                              << (survived ? "survives" : "rejects") << '\n';
                    std::swap(split_a,split_b);
                }
            }
        }
        ++passed;
        for (int i=0; i<size; ++i)
            for (int j=0; j<size; ++j)
                if (reach[i] & bit(j)) prior[j] |= bit(i);
        Quad open[64]{}; int depth[4]{};
        bool valid = extends(prior,neighbors,bit(size)-1,open,depth);
        if (probe) {
            std::cout << "exact stack search: " << (valid ? "yes" : "no") << '\n';
            return 0;
        }
        if (!valid) {
            std::cout << "n=" << n << " sample=" << t << " bits=";
            for (auto e : edges) std::cout << e.label;
            std::cout << '\n'; return 0;
        }
    }
    std::cout << "n=" << n << " tested=" << trials << " passed=" << passed << " false positives=0\n";
}
