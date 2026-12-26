// Read the F records from scan. Validate every successful direct request.
// For all remaining requests, send explicit candidate colorings to repair.py.
#include "map.hpp"
#include <map>

using namespace disks;
using std::string;

struct Polygon {
    int n;
    array<int, 4> v;
    Sites mask;
};

// Independent check for direct requests. Infer the boundary from the
// monochromatic sides and the two-color component partition. Search
// state, vertex order and the disjoint-set data are not used here.
void check(const Sphere &s, const vector<Polygon> &face,
           const array<array<Sites, 8>, max_faces> &answer, int num) {
    Sites sites = s.all ^ s.four;
    Sites cache[max_faces * 8];
    int label[max_faces * 8][limit];
    int count = 0, verified = 0;
    for (int j = 0; j < (int) face.size(); ++j) {
        const auto &f = face[j];
        int r = f.n;
        for (int k = 0; k < (r == 3 ? 3 : 8); ++k) {
            Sites red = answer[j][k];
            if (!red) continue;
            ++verified;
            int id = 0;
            while (id < count && cache[id] != red) ++id;
            int *part = label[id];
            if (id == count) {
                require(!(red & ~sites), "center colored");
                cache[count++] = red;
                Sites unseen = sites;
                while (unseen) {
                    int root = take(unseen), edges = 0, size = 0;
                    Sites live = site(root);
                    Sites same = (red & live) ? red : (sites ^ red);
                    while (live) {
                        int u = take(live);
                        part[u] = root;
                        ++size;
                        Sites next = s.neighbors[u] & same;
                        edges += popcount(next);
                        live |= unseen & next;
                        unseen &= ~next;
                    }
                    require(edges == 2 * (size - 1), "cycle in a direct witness");
                }
            }
            // k is the singleton at triangles. At quadrangles, normalize
            // corner zero to red. Codes 2 and 7 both mean alternation.
            int change = 0;
            for (int i = 0; i < r; ++i) {
                int u = f.v[i], v = f.v[(i + 1) % r];
                if (((red >> u) ^ (red >> v)) & 1) change |= 1 << i;
            }
            if (r == 3) {
                require(change == (7 ^ (1 << ((k + 1) % 3))), "wrong triangular turn");
            } else {
                static constexpr int sides[8] = {9, 10, 15, 12, 5, 6, 3, 15};
                require(change == sides[k], "wrong quadrangular contacts");
                if (k == 2) require(part[f.v[1]] != part[f.v[3]], "first pairing");
                if (k == 7) require(part[f.v[0]] != part[f.v[2]], "second pairing");
            }
        }
    }
    require(verified == num, "coverage of direct witnesses");
}

struct Search {
    vector<Polygon> faces;
    Sites adj[limit], earlier[limit];
    int ord[limit], h, t, top, count, parent[limit], history[limit];
    Sites need[max_faces];
    array<array<Sites, 8>, max_faces> answer;
    // Only used on the small minority of maps requiring repairs.
    std::map<int, std::map<Bits, Sites>> options;

    void init(const Sphere &s) {
        require(s.n >= 8 && s.independent(s.four), "bad F record");
        Sites sites = s.all & ~s.four;
        h = popcount(sites);
        faces.clear();
        for (auto [a, b, c] : s.triangles()) {
            Sites mask = site(a) | site(b) | site(c);
            if (!(mask & s.four)) faces.push_back({3, {a, b, c, 0}, mask});
        }
        t = (int) faces.size();
        for (Sites set = s.four; set;) {
            int x = take(set);
            const auto &w = s.rotation[x];
            faces.push_back({4, {w[0], w[1], w[2], w[3]}, s.neighbors[x]});
        }
        require(t + 4 * popcount(s.four) == 2 * s.n - 4, "face counts");
        count = 0;
        options.clear();
        for (int j = 0; j < (int) faces.size(); ++j) {
            need[j] = j < t ? 7 : 255;
            answer[j].fill(0);
            count += popcount(need[j]);
        }
        Sites free = sites;
        top = 0;
        for (int i = 0; i < h; ++i) {
            int best = -1, x = -1;
            for (Sites left = free; left;) {
                int y = take(left);
                int score = 32 * popcount(s.neighbors[y] & (sites ^ free))
                          + popcount(s.neighbors[y] & sites);
                if (score > best) best = score, x = y;
            }
            ord[i] = x;
            adj[x] = s.neighbors[x] & sites;
            earlier[x] = adj[x] & ~free;
            free ^= site(x);
            parent[x] = x;
        }
    }

    int find(int x) const {
        while (parent[x] != x) x = parent[x];
        return x;
    }

    Sites requests(int j, Sites red) const {
        auto &f = faces[j];
        Sites z = f.mask & red;
        if (!z || z == f.mask) return 0;
        const auto &v = f.v;
        if (j < t) {
            if (popcount(z) == 2) z ^= f.mask;
            return z == site(v[0]) ? 1 : z == site(v[1]) ? 2 : 4;
        }
        if (!(z & site(v[0]))) z ^= f.mask;
        int k = int((z >> v[1]) & 1) + 2 * int((z >> v[2]) & 1)
              + 4 * int((z >> v[3]) & 1);
        if (k != 2) return site(k);
        return (find(v[1]) != find(v[3]) ? site(2) : 0)
             | (find(v[0]) != find(v[2]) ? site(7) : 0);
    }

    void record(Sites red, int rank) {
        Bits missed = 0;
        if (rank) {
            for (int j = 0; j < (int) faces.size(); ++j) {
                Sites w = faces[j].mask & red;
                if (w && w != faces[j].mask) continue;
                if (j >= t) return;
                for (Bits old = missed; old;) {
                    if (popcount(faces[take(old)].mask & faces[j].mask) >= 2) return;
                }
                missed |= bit(j);
            }
            if (popcount(missed) != rank) return;
        }
        for (int j = 0; j < (int) faces.size(); ++j) {
            if (!need[j]) continue;
            Sites goals = need[j] & requests(j, red);
            if (!rank) {
                need[j] ^= goals;
                count -= popcount(goals);
                while (goals) answer[j][take(goals)] = red;
            } else {
                while (goals) options[8 * j + take(goals)].emplace(missed, red);
            }
        }
    }

    // When inserting x, join each earlier same-color neighbor to x.
    // A redundant union increments the cycle rank by one.
    void visit(int i, Sites red, int rank, int bound) {
        if (i == h) {
            if (rank == bound) record(red, rank);
            return;
        }
        int x = ord[i];
        for (int a = 0; a <= int(i != 0); ++a) {
            int saved = top, rho = rank;
            Sites nbrs = earlier[x] & (a ? red : ~red);
            while (nbrs) {
                int v = find(take(nbrs));
                if (v == x) {
                    if (++rho > bound) break;
                } else {
                    parent[v] = x;
                    history[top++] = v;
                }
            }
            if (rho <= bound) visit(i + 1, red | (a ? site(x) : 0), rho, bound);
            while (top > saved) {
                int v = history[--top];
                parent[v] = v;
            }
            if (!count) return;
        }
    }
};

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    require(argc == 2, "usage: openings ORDER < scan.rows");
    int n = std::stoi(argv[1]);
    Bits maps = 0, tri = 0, quad = 0, rt = 0, rq = 0, skip = 0;
    Search q;
    Sphere s;
    string tag, word;
    while (std::cin >> tag) {
        if (tag == "P") {
            int point;
            require(bool(std::cin >> point >> word), "short P record");
            ++skip;
            continue;
        }
        require(tag == "F" && bool(std::cin >> word), "F record");
        s.parse(word);
        require(s.n == n, "wrong order");
        ++maps;
        q.init(s);
        tri += q.t * 3;
        quad += popcount(s.four) * 8;
        const int total = q.count;
        q.visit(0, 0, 0, 0);
        check(s, q.faces, q.answer, total - q.count);
        if (!q.count) continue;
        q.visit(0, 0, 0, 1);
        q.visit(0, 0, 0, 2);
        int todo = 0;
        for (int j = 0; j < (int) q.faces.size(); ++j) {
            for (Sites left = q.need[j]; left;) {
                int k = take(left);
                (j < q.t ? rt : rq)++;
                ++todo;
                std::cout << word << ' ' << j << ' ' << k;
                for (auto [omitted, red] : q.options[8 * j + k]) {
                    std::cout << ' ' << red;
                }
                std::cout << '\n';
            }
        }
        require(todo == q.count, "coverage of remaining requests");
    }
    require(std::cin.eof() && !std::cin.bad() && std::cout.flush().good(), "stream error");
    std::cerr << n << " maps " << maps << " triangles " << tri << " repair " << rt
              << " quadrangles " << quad << " repair " << rq << " skipped " << skip << '\n';
}
