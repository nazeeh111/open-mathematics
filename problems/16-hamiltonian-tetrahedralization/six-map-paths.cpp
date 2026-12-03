// Six cyclic rows per map (seven with argument 7), each given by its size and its cyclic list of bundle IDs.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Map = vector<vector<int>>;
constexpr int limit = 60;
Mask bit(int i) { return Mask{1} << i; }

struct Expansion {
    array<Mask, limit> adj{};
    array<Mask, 7> rows{};
    int count = 0;

    void join(int u, int v) {
        adj[u] |= bit(v);
        adj[v] |= bit(u);
    }

    Expansion(const Map &map, unsigned doubled) {
        array<vector<int>, 15> first;
        for (size_t v = 0; v < map.size(); ++v) {
            vector<int> cycle;
            for (int e : map[v]) {
                int n = 1 + ((doubled >> e) & 1);
                vector<int> block;
                for (int j = 0; j < n; ++j) {
                    rows[v] |= bit(count);
                    block.push_back(count++);
                }
                if (first[e].empty())
                    first[e] = block;
                else
                    for (int j = 0; j < n; ++j)
                        join(block[j], first[e][n - 1 - j]);
                cycle.insert(cycle.end(), block.begin(), block.end());
            }
            for (size_t j = 0; j < cycle.size(); ++j)
                join(cycle[j], cycle[(j + 1) % cycle.size()]);
        }
    }

    array<int, limit> witness{};

    bool extend(int u, Mask left, int depth) {
        witness[depth] = u;
        if (!left) return true;
        Mask choices = adj[u] & left;
        if (!choices) return false;
        int ends = 0;
        Mask live = left | bit(u);
        for (Mask s = left; s; s &= s-1) {
            int d = popcount(adj[countr_zero(s)] & live);
            if (!d || (d == 1 && ++ends > 1)) return false;
        }
        // After leaving u a spanning continuation must stay connected.
        Mask visited = left & -left, wave = visited;
        while (wave) {
            Mask next = 0;
            for (Mask w = wave; w; w &= w-1)
                next |= adj[countr_zero(w)];
            wave = next & left & ~visited;
            visited |= wave;
        }
        if (visited != left) return false;
        for (Mask s = choices; s; s &= s-1) {
            int v = countr_zero(s);
            if (extend(v, left ^ bit(v), depth+1)) return true;
        }
        return false;
    }

    bool check(int omitted) {
        Mask nodes = (bit(count) - 1) ^ rows[omitted];
        Mask starts = nodes, forced = 0;
        for (Mask s = nodes; s; s &= s-1) {
            int v = countr_zero(s);
            if (popcount(adj[v] & nodes) == 1) forced |= bit(v);
        }
        if (popcount(forced) > 2) return false;
        if (forced) starts = forced & -forced;
        for (Mask s = starts; s; s &= s-1) {
            int v = countr_zero(s);
            if (!extend(v, nodes ^ bit(v), 0)) continue;
            Mask seen = 0;
            for (int i = 0; i < popcount(nodes); ++i) {
                int x = witness[i];
                if (!(bit(x) & nodes) || (bit(x) & seen) ||
                    (i && !(adj[witness[i-1]] & bit(x))))
                    throw runtime_error("invalid witness");
                seen |= bit(x);
            }
            if (seen != nodes) throw runtime_error("incomplete witness");
            return true;
        }
        return false;
    }
};

int main(int argc, char **argv) {
    int n = argc == 2 ? stoi(argv[1]) : 6;
    if (argc > 2 || (n != 6 && n != 7)) return 2;
    int max_edges = 3*n - 6;
    size_t maps = 0, profiles = 0, omissions = 0;
    while (cin >> ws && !cin.eof()) {
        Map rows(n);
        array<int, 15> uses{};
        int edges = 0;
        for (auto &row : rows) {
            int degree;
            if (!(cin >> degree) || degree < 2 || degree > max_edges)
                throw runtime_error("invalid degree");
            row.resize(degree);
            unsigned at_row = 0;
            for (int &e : row) {
                if (!(cin >> e) || e < 0 || e >= max_edges || (at_row & (1u << e)))
                    throw runtime_error("invalid incidence");
                at_row |= 1u << e;
                ++uses[e];
                edges = max(edges, e+1);
            }
        }
        for (int e = 0; e < edges; ++e)
            if (uses[e] != 2) throw runtime_error("invalid bundle");
        ++maps;
        for (unsigned doubled = 0; doubled < (1u << edges); ++doubled) {
            Expansion graph(rows, doubled);
            bool found = false;
            for (int v = 0; v < n && !found; ++v) {
                ++omissions;
                found = graph.check(v);
            }
            ++profiles;
            if (!found) {
                cout << "uncovered map " << maps << " doubled mask " << doubled << '\n';
                for (const auto &row : rows) {
                    cout << row.size();
                    for (int e : row) cout << ' ' << e;
                    cout << '\n';
                }
                return 1;
            }
        }
    }
    if (!maps || !cin.eof()) return 2;
    cout << "maps " << maps << " profiles " << profiles << " omission searches "
         << omissions << '\n';
}
