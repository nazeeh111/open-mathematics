// Find distinct facial deletions with traceable complements in planar_code.
// Emit the standard certificate format used by ../../catalogue/verify.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Graph = std::vector<std::array<int, 3>>;
using Vertices = std::vector<int>;
Mask bit(int v) { return Mask(1) << v; }
int first(Mask m) { return __builtin_ctzll(m); }
int size(Mask m) { return __builtin_popcountll(m); }

std::vector<Vertices> boundaries(const Graph& rot) {
    std::vector<std::array<bool, 3>> used(rot.size(), {false, false, false});
    std::vector<Vertices> faces;
    for (int s = 0; s < int(rot.size()); ++s) {
        for (int side = 0; side < 3; ++side) {
            if (used[s][side]) continue;
            int u = s, i = side;
            Vertices face;
            do {
                if (used[u][i]) throw std::runtime_error("inconsistent rotation");
                face.push_back(u);
                used[u][i] = true;
                int v = rot[u][i];
                auto k = std::find(rot[v].begin(), rot[v].end(), u);
                if (k == rot[v].end()) throw std::runtime_error("unpaired edge");
                i = (int(k - rot[v].begin()) + 1) % 3;
                u = v;
            } while (u != s || i != side);
            faces.push_back(face);
        }
    }
    std::stable_sort(faces.begin(), faces.end(), [](const auto& a, const auto& b) {
        return a.size() > b.size();
    });
    return faces;
}

bool connected(const std::vector<Mask>& adj, Mask left) {
    Mask front = bit(first(left)), seen = front;
    while (front) {
        Mask neighbors = adj[first(front)] & left & ~seen;
        front = (front & (front - 1)) | neighbors;
        seen |= neighbors;
    }
    return seen == left;
}

bool find_path(const std::vector<Mask>& adj, Mask left, Vertices& path, long long& budget) {
    if (budget == 0) return false;
    --budget;
    if (!left) return true;
    int tail = path.back();
    Mask options = left & adj[tail];
    if (!options) return false;
    if (size(options) > 1 && !connected(adj, left)) return false;
    Mask remaining = left | bit(tail);
    int leaves = 0;
    for (Mask scan = left; scan; scan &= scan - 1) {
        int degree = size(adj[first(scan)] & remaining);
        if (!degree || (degree == 1 && ++leaves > 1)) return false;
    }
    std::array<int, 3> neighbors{};
    int count = 0;
    for (Mask scan = options; scan; scan &= scan - 1) neighbors[count++] = first(scan);
    std::stable_sort(neighbors.begin(), neighbors.begin() + count, [&](int a, int b) {
        return size(left & adj[a]) < size(left & adj[b]);
    });
    for (int i = 0; i < count; ++i) {
        int v = neighbors[i];
        path.push_back(v);
        if (find_path(adj, left ^ bit(v), path, budget)) return true;
        path.pop_back();
    }
    return false;
}

struct CoverageCounts {
    int initial = 0;
    long long additional = 0;
};

bool emit(const Graph& rot, int required, std::istream* seeds, CoverageCounts& counts) {
    int n = int(rot.size());
    std::vector<Mask> adj(n);
    for (int u = 0; u < n; ++u) for (int v : rot[u]) adj[u] |= bit(v);
    int found = 0;
    const auto faces = boundaries(rot);
    std::vector<bool> solved(faces.size(), false);
    std::vector<Mask> face_masks(faces.size()), neighbors(faces.size());
    std::vector<int> priority;
    for (std::size_t i = 0; i < faces.size(); ++i) {
        for (int v : faces[i]) face_masks[i] |= bit(v);
        priority.push_back(int(i));
    }
    Mask possible = bit(int(faces.size())) - 1;
    if (seeds) {
        for (std::size_t i = 0; i < faces.size(); ++i)
            for (std::size_t j = 0; j < faces.size(); ++j)
                if (i != j && (face_masks[i] & face_masks[j]))
                    neighbors[i] |= bit(int(j));
        for (int j = 0; j < required; ++j) {
            std::string line;
            if (!std::getline(*seeds, line)) throw std::runtime_error("missing seed");
            std::istringstream tokens(line);
            int order, k;
            if (!(tokens >> order >> k) || order != n || k < 3 || k >= n)
                throw std::runtime_error("invalid seed header");
            Mask boundary = 0;
            for (int b = 0; b < k; ++b) {
                int v;
                if (!(tokens >> v) || v < 1 || v > n) throw std::runtime_error("invalid seed vertex");
                boundary |= bit(v-1);
            }
            auto pos = std::find(face_masks.begin(), face_masks.end(), boundary);
            if (pos == face_masks.end()) throw std::runtime_error("nonfacial seed");
            int i = int(pos - face_masks.begin());
            if (solved[i]) throw std::runtime_error("duplicate seed");
            solved[i] = true;
            possible &= neighbors[i];
            std::cout << line << '\n';
            ++found;
        }
        if (!possible) {
            ++counts.initial;
            std::cout << "0\n";
            return true;
        }
        std::stable_sort(priority.begin(), priority.end(), [&](int i, int j) {
            return size(possible & neighbors[i]) < size(possible & neighbors[j]);
        });
    }
    // Short searches on many start/face choices precede costly failed ones.
    // The final pass removes the practical node cutoff.
    for (long long limit : {100LL, 5000LL, std::numeric_limits<long long>::max()}) {
        for (int i : priority) {
            if (solved[i] || (seeds && (possible & neighbors[i]) == possible)) continue;
            const auto& face = faces[i];
            Mask remaining = bit(n) - 1;
            for (int v : face) remaining &= ~bit(v);
            Vertices starts;
            for (Mask m = remaining; m; m &= m - 1) starts.push_back(first(m));
            std::stable_sort(starts.begin(), starts.end(), [&](int a, int b) {
                return size(adj[a] & remaining) < size(adj[b] & remaining);
            });
            // An existing leaf has to be one end, so one orientation suffices.
            if (size(adj[starts.front()] & remaining) == 1) starts.resize(1);
            for (int v : starts) {
                Vertices path{v};
                long long budget = limit;
                if (!find_path(adj, remaining ^ bit(v), path, budget)) continue;
                std::cout << n << ' ' << face.size();
                for (int x : face) std::cout << ' ' << x + 1;
                for (int x : path) std::cout << ' ' << x + 1;
                std::cout << '\n';
                solved[i] = true;
                ++found;
                if (!seeds) {
                    if (found == required) return true;
                    break;
                }
                ++counts.additional;
                possible &= neighbors[i];
                if (!possible) {
                    std::cout << "0\n";
                    return true;
                }
                break;
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4) return 2;
    std::ifstream seed_file;
    if (argc == 4) {
        seed_file.open(argv[3]);
        if (!seed_file) return 2;
    }
    CoverageCounts counts;
    const int required = std::stoi(argv[2]);
    if (required < 1) return 2;
    std::ifstream in(argv[1], std::ios::binary);
    for (char c : std::string(">>planar_code<<")) if (in.get() != c) return 2;
    int n, graph = 0;
    while ((n = in.get()) != EOF) {
        if (n < 4 || n > 62) return 2;
        Graph rot(n);
        for (auto& row : rot) {
            for (auto& v : row) {
                v = in.get() - 1;
                if (v < 0 || v >= n) return 2;
            }
            if (in.get() != 0) return 2;
        }
        if (!emit(rot, required, argc == 4 ? &seed_file : nullptr, counts)) {
            std::cerr << "Only a partial result on record " << graph + 1 << '\n';
            return 1;
        }
        ++graph;
    }
    if (argc == 4) {
        if (seed_file.peek() != EOF) return 2;
        std::cerr << graph << " verified by search, " << counts.initial
                  << " covered by original seeds, " << counts.additional << " extra witnesses\n";
    } else {
        std::cerr << graph << " graphs with " << required << " face witnesses each\n";
    }
}
