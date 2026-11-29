// Read planar_code rotations, output a facial boundary and a complementary path.
// Each output line is "n k", k face vertices, and n-k path vertices (1-based).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Rotation = std::vector<std::array<int, 3>>;

Mask bit(int i) { return Mask(1) << i; }
int first(Mask m) { return __builtin_ctzll(m); }
int size(Mask m) { return __builtin_popcountll(m); }

std::vector<std::vector<int>> faces(const Rotation& rot) {
    std::vector<std::array<bool, 3>> seen(rot.size(), {false, false, false});
    std::vector<std::vector<int>> result;
    for (int start = 0; start < int(rot.size()); ++start) {
        for (int edge = 0; edge < 3; ++edge) {
            if (seen[start][edge]) continue;
            int u = start, e = edge;
            std::vector<int> face;
            do {
                if (seen[u][e]) throw std::runtime_error("broken rotation");
                seen[u][e] = true;
                face.push_back(u);
                int v = rot[u][e];
                auto pos = std::find(rot[v].begin(), rot[v].end(), u);
                if (pos == rot[v].end()) throw std::runtime_error("asymmetric edge");
                e = (int(pos - rot[v].begin()) + 1) % 3;
                u = v;
            } while (u != start || e != edge);
            result.push_back(face);
        }
    }
    std::stable_sort(result.begin(), result.end(), [](const auto& a, const auto& b) {
        return a.size() > b.size();
    });
    return result;
}

bool extend(const std::vector<Mask>& adj, Mask left, std::vector<int>& path) {
    if (!left) return true;
    int tail = path.back();
    Mask allowed = left | bit(tail);
    int leaves = 0;
    for (Mask rest = left; rest; rest &= rest - 1) {
        int degree = size(adj[first(rest)] & allowed);
        if (degree == 0 || (degree == 1 && ++leaves > 1)) return false;
    }
    Mask next = left & adj[tail];
    while (next) {
        int v = first(next);
        next &= next - 1;
        path.push_back(v);
        if (extend(adj, left ^ bit(v), path)) return true;
        path.pop_back();
    }
    return false;
}

bool emit(const Rotation& rot) {
    int n = int(rot.size());
    std::vector<Mask> adj(n);
    for (int u = 0; u < n; ++u)
        for (int v : rot[u]) adj[u] |= bit(v);
    for (const auto& face : faces(rot)) {
        Mask keep = bit(n) - 1;
        for (int v : face) keep &= ~bit(v);
        for (Mask starts = keep; starts; starts &= starts - 1) {
            int v = first(starts);
            std::vector<int> path{v};
            if (!extend(adj, keep ^ bit(v), path)) continue;
            std::cout << n << " " << face.size();
            for (int x : face) std::cout << ' ' << x + 1;
            for (int x : path) std::cout << ' ' << x + 1;
            std::cout << '\n';
            return true;
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream in(argv[1], std::ios::binary);
    const std::string header = ">>planar_code<<";
    for (char c : header) if (in.get() != c) return 2;
    int n, graphs = 0;
    while ((n = in.get()) != EOF) {
        if (n < 4 || n >= 64) return 2;
        Rotation rot(n);
        for (auto& neighbors : rot) {
            for (auto& v : neighbors) {
                v = in.get() - 1;
                if (v < 0 || v >= n) return 2;
            }
            if (in.get() != 0) return 2;
        }
        if (!emit(rot)) {
            std::cerr << "No certificate at graph " << graphs+1 << '\n';
            return 1;
        }
        ++graphs;
    }
    std::cerr << graphs << " certificates\n";
}
