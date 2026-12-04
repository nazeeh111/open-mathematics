// Read plantri ASCII rotations. Prove all local port decorations admit a
// compatible simple dual path whose crossed primal edges form a forest.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace std;
using Mask = uint64_t;

struct Side {
    int neighbor, position, reverse_position, end_a, end_b;
};

struct Test {
    vector<vector<Side>> dual;
    vector<Mask> paths;
    Mask uncovered = 0;

    Test(int n, const string& rotation) {
        assert(4 <= n && n <= 23);
        vector<string> rows;
        istringstream input(rotation);
        string row;
        while (getline(input, row, ',')) rows.push_back(row);
        assert(int(rows.size()) == n);

        set<pair<int,int>> seen;
        vector<vector<int>> faces;
        for (int a = 0; a < n; ++a) {
            for (char letter : rows[a]) {
                int b = letter - 'a';
                if (seen.contains({a,b})) continue;
                vector<int> face;
                int u = a, v = b;
                do {
                    bool fresh = seen.insert({u,v}).second;
                    assert(fresh);
                    face.push_back(u);
                    size_t j = rows.at(v).find(char('a' + u));
                    assert(j != string::npos);
                    int w = rows[v][(j+1) % rows[v].size()] - 'a';
                    u = v;
                    v = w;
                } while (u != a || v != b);
                faces.push_back(face);
            }
        }
        stable_sort(faces.begin(), faces.end(), [](const auto& a, const auto& b) {
            return a.size() < b.size();
        });
        assert(int(faces.size()) == n-1);
        map<pair<int,int>, vector<pair<int,int>>> owners;
        for (int i = 0; i < int(faces.size()); ++i) {
            const auto& f = faces[i];
            assert(f.size() == (i < 2 ? 3 : 4));
            for (int j = 0; j < int(f.size()); ++j)
                owners[minmax(f[j], f[(j+1) % f.size()])].push_back({i,j});
        }
        dual.resize(faces.size());
        for (const auto& [edge, sides] : owners) {
            assert(sides.size() == 2);
            auto [i,p] = sides[0];
            auto [j,q] = sides[1];
            dual[i].push_back({j,p,q,edge.first,edge.second});
            dual[j].push_back({i,q,p,edge.first,edge.second});
        }
    }

    void enumerate(int v, int entry, Mask visited, array<int,24> components, Mask blocked_by) {
        if (v == 1) {
            paths.push_back(blocked_by);
            return;
        }
        for (Side e : dual[v]) {
            Mask next_bit = Mask(1) << e.neighbor;
            if (visited & next_bit) continue;
            if (components[e.end_a] == components[e.end_b]) continue;
            auto merged = components;
            replace(merged.begin(), merged.end(), components[e.end_a], components[e.end_b]);
            Mask next_blockers = blocked_by;
            if (v >= 2) {
                // Opposite ports in one forbidden pair have the same nonzero
                // bitwise difference (1, 2 or 3) as the complementary pair.
                int label = (e.position ^ entry) - 1;
                assert(0 <= label && label < 3);
                next_blockers |= Mask(1) << (3*(v-2) + label);
            }
            enumerate(e.neighbor, e.reverse_position, visited | next_bit, merged, next_blockers);
        }
    }

    bool all_covered(Mask assigned, Mask fixed) {
        // Look for a decoration hitting the blockers of EVERY candidate path.
        Mask choices = 0;
        int fewest = 1000;
        for (Mask blockers : paths) {
            if (blockers & assigned) continue;
            Mask remaining = blockers & ~fixed;
            if (!remaining) return true;
            if (popcount(remaining) < fewest) {
                fewest = popcount(remaining);
                choices = remaining;
            }
        }
        if (!choices) {
            uncovered = assigned;
            return false;
        }
        while (choices) {
            Mask bit = choices & -choices;
            int field = countr_zero(bit) / 3;
            if (!all_covered(assigned | bit, fixed | (Mask(7) << (3*field)))) return false;
            choices ^= bit;
        }
        return true;
    }

    bool run() {
        array<int,24> components;
        iota(components.begin(), components.end(), 0);
        enumerate(0, -1, 1, components, 0);
        sort(paths.begin(), paths.end());
        paths.erase(unique(paths.begin(), paths.end()), paths.end());
        return all_covered(0, 0);
    }
};

int main() {
    int n;
    string rotation;
    long long count = 0;
    while (cin >> n >> rotation) {
        Test t(n, rotation);
        ++count;
        if (!t.run()) {
            cout << "uncovered record " << count << " " << rotation
                 << " partial decoration " << t.uncovered << endl;
            return 1;
        }
    }
    if (!cin.eof() || !count) return 2;
    cout << "all passed " << count << endl;
}
