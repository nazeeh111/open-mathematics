// Verify the two exceptional links and both opposite continuations
// directly in the cubic dual. Input is plantri ASCII on at most 23 sites.
// This search uses no states and does not assume planar tree duality.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Mask = std::uint64_t;
using Face = array<int,3>;
using Side = pair<int,int>;

Mask bit(int i) {
    assert(0 <= i && i < 64);
    return Mask(1) << i;
}

struct Map {
    vector<Face> faces, adj;
    vector<Side> edges;
    int owner[23][23];
    Mask odd = 0;

    explicit Map(int n, const string &code) {
        assert(4 <= n && n <= 23);
        for (auto &row : owner)
            for (int &x : row) x = -1;
        istringstream in(code);
        string word;
        for (int i=0; i<n; ++i) {
            getline(in,word,',');
            int d = int(word.size());
            assert(3 <= d && d < n);
            if (d % 2) odd |= bit(i);
            Mask seen = bit(i);
            for (int j=0; j<d; ++j) {
                int a = word[j]-'a', b = word[(j+1)%d]-'a';
                assert(a >= 0 && a < n && b >= 0 && b < n && !(seen & bit(a)));
                seen |= bit(a);
                if (i < a) edges.emplace_back(i,a);
                if (i < a && i < b) {
                    assert(owner[i][a] < 0 && owner[a][b] < 0 && owner[b][i] < 0);
                    owner[i][a] = owner[a][b] = owner[b][i] = int(faces.size());
                    faces.push_back({i,a,b});
                }
            }
        }
        assert(int(faces.size()) == 2*n-4 && int(edges.size()) == 3*n-6);
        for (auto [a,b,c] : faces) {
            assert(owner[b][a]>=0 && owner[c][b]>=0 && owner[a][c]>=0);
            adj.push_back({owner[b][a],owner[c][b],owner[a][c]});
        }
    }

    // Seek a spanning path from s to t outside the two removed faces.
    // Require the other exceptional edge uv in the path.
    bool search(int s, int t, Mask left, int u, int v, bool used) const {
        if (s == t) return !left && used;
        for (int x : adj[s]) {
            if (!(left & bit(x))) continue;
            bool cross = (s==u && x==v) || (s==v && x==u);
            if (!used && !cross && (s==u || s==v)) continue;
            if (search(x,t,left ^ bit(x),u,v,used || cross)) return true;
        }
        return false;
    }

    bool test(Side e, Side f) const {
        auto [x,y] = f;
        int r = owner[x][y], s = owner[y][x];
        int a = x^y, b = a;
        for (int i : faces[r]) a ^= i;
        for (int i : faces[s]) b ^= i;
        int u = owner[e.first][e.second], v = owner[e.second][e.first];
        Mask keep = (bit(int(faces.size()))-1) ^ bit(r) ^ bit(s);
        // Boundary order is x,a,y,b. Each ordered side sees its
        // exterior triangle, since r,s are oriented as x,y,a and y,x,b.
        for (auto [p,q] : {Side{owner[x][a], owner[y][b]},
                            Side{owner[a][y], owner[b][x]}}) {
            if (!(keep & bit(p)) || !(keep & bit(q)) ||
                !search(p,q,keep ^ bit(p),u,v,false)) return false;
        }
        return true;
    }
};

int main() {
    int n;
    long long read=0, eligible=0, pairs=0;
    string code;
    while (cin >> n >> code) {
        ++read;
        Map G(n,code);
        bool found=false;
        for (auto e : G.edges) for (auto f : G.edges) if (e < f) {
            Mask boundary = bit(e.first)^bit(e.second)^bit(f.first)^bit(f.second);
            if (boundary != G.odd) continue;
            ++pairs;
            found=true;
            if (!G.test(e,f) || !G.test(f,e)) {
                cerr << "failed " << n << ' ' << code << ' '
                     << e.first << ',' << e.second << ' '
                     << f.first << ',' << f.second << '\n';
                return 1;
            }
        }
        if (found) ++eligible;
    }
    if (!cin.eof() || !pairs) return 2;
    cout << "read " << read << " eligible " << eligible << " pairs " << pairs
         << " passages " << 4*pairs << '\n';
}
