// Exhaustive Hall-budget checks on the supplied rotation systems.
// Compile with C++17 and assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using namespace std;
using Face = array<int, 3>;
using Mask = uint32_t;
using Total = uint64_t;

Mask bit(int i) { return Mask(1) << i; }
int pop(Mask x) { return __builtin_popcount(x); }
Face sorted_face(int x, int y, int z) {
    Face t = {x, y, z};
    sort(t.begin(), t.end());
    return t;
}

struct Sphere {
    int n;
    vector<Face> faces;
    vector<vector<int>> neighbors;
    vector<Mask> around;
    vector<vector<Mask>> side;
    Mask on_separator = 0;

    Sphere(int n, string rotation) : n(n), neighbors(n), around(n),
                                     side(n, vector<Mask>(n)) {
        assert(4 <= n && n <= 12);
        int v = 0;
        for (char c : rotation) {
            if (c == ',') {
                ++v;
            } else {
                assert(v < n && 'a' <= c && c < 'a'+n);
                neighbors[v].push_back(c-'a');
            }
        }
        assert(v == n-1);
        map<Face, int> number;
        for (int u = 0; u < n; ++u) {
            const auto& a = neighbors[u];
            int d = a.size();
            assert(d >= 3 && set<int>(a.begin(), a.end()).size() == a.size());
            for (int j = 0; j < d; ++j) {
                int x = a[j], y = a[(j+1)%d];
                assert(x != u && y != u);
                auto t = sorted_face(u, x, y);
                if (!number.count(t)) {
                    number[t] = int(faces.size());
                    faces.push_back(t);
                }
                Mask id = bit(number.at(t));
                around[u] |= id;
                side[u][x] |= id;
                side[u][y] |= id;
            }
        }
        assert(int(faces.size()) == 2*n-4);
        Mask visited = bit(0);
        for (int i = 0; i < n; ++i)
            for (int u = 0; u < n; ++u) if (visited & bit(u))
                for (int w : neighbors[u]) visited |= bit(w);
        assert(visited == bit(n)-1);
        for (int u = 0; u < n; ++u) {
            for (int w : neighbors[u])
                assert(pop(side[u][w]) == 2 && side[u][w] == side[w][u]);
            for (int v = u+1; v < n; ++v) if (side[u][v])
                for (int w = v+1; w < n; ++w) if (side[u][w] && side[v][w])
                    if (!number.count({u, v, w}))
                        on_separator |= bit(u) | bit(v) | bit(w);
        }
    }
};

struct Counts {
    Total graphs = 0, roots = 0, free_sets = 0, fixed_sets = 0, deficient = 0;
};

void check(const Sphere& s, bool four, Counts& total) {
    ++total.graphs;
    if (four) assert(!s.on_separator && s.n >= 6);
    int L = s.faces.size();
    Mask limit = bit(L);
    // Each active site contributes one unless its present faces cannot
    // form a single allowed class. In that case it contributes two.
    vector<uint8_t> budget(limit);
    vector<Mask> weak(limit);
    for (int u = 0; u < s.n; ++u) {
        vector<uint8_t> local(limit);
        for (Mask a = s.around[u]; a; a = (a-1)&s.around[u]) {
            local[a] = 1;
            if (pop(a) <= 2) continue;
            if (s.on_separator & bit(u)) local[a] = 2;
            for (int v : s.neighbors[u]) {
                Mask edge = s.side[u][v];
                if ((a & edge) == edge) local[a] = 2;
            }
        }
        for (Mask h = 1; h < limit; ++h) {
            int c = local[h & s.around[u]];
            budget[h] += c;
            if (c == 1) weak[h] |= bit(u);
        }
    }
    auto price = [&](int u, Mask h) {
        return !(h & s.around[u]) ? 0 : (weak[h] & bit(u)) ? 1 : 2;
    };
    for (int i = 0; i < L; ++i) for (int r = 0; r < 3; ++r) {
        ++total.roots;
        int x = s.faces[i][(r+1)%3], y = s.faces[i][r], z = s.faces[i][(r+2)%3];
        Mask F = bit(i), G = s.side[x][z]^F, free_faces = (limit-1)^F;
        Mask A = s.around[y] & free_faces;
        Mask B = (s.around[x] | s.around[z]) & (free_faces^G);
        auto support = [&](Mask q) {
            Mask active = 0;
            for (int u = 0; u < s.n; ++u) if (q & s.around[u]) active |= bit(u);
            return active & ~(bit(x)|bit(y)|bit(z));
        };
        Mask SA = support(A), SB = support(B);
        if (four) assert(pop(A) == pop(SA)+1 && pop(B) == pop(SB)+1);
        for (Mask h = free_faces; h; h = (h-1)&free_faces) {
            int c = budget[h] - price(x,h) - price(y,h) - price(z,h);
            int requests = pop(h);
            ++total.free_sets;
            assert(c + int(bool(h & s.around[z])) >= requests);
            if (!four || (h & G)) continue;
            ++total.fixed_sets;
            if (c >= requests) continue;
            ++total.deficient;
            // Deficiency one means every actual violation realizes every
            // local minimum, forcing the indicated repeated-label pairs.
            assert(requests == c+1);
            bool fan = (h&A) == A && (weak[h]&SA) == SA;
            bool pair = (h&B) == B && (weak[h]&SB) == SB;
            assert(fan || pair);
        }
    }
}

int main(int argc, char** argv) {
    int cap = argc > 1 ? stoi(argv[1]) : 12;
    for (bool four : {false, true}) {
        string file = four ? "four.txt" : "simple.txt";
        ifstream in(file);
        assert(in && 6 <= cap && cap <= 12);
        int n;
        string code;
        Counts c;
        while (in >> n >> code) if (n <= cap) check(Sphere(n, code), four, c);
        assert(in.eof() && c.graphs);
        cout << file << " graphs=" << c.graphs << " roots=" << c.roots
             << " free=" << c.free_sets << " fixed=" << c.fixed_sets
             << " deficient=" << c.deficient << endl;
    }
}
