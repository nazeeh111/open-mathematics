// First pass. Read the full plantri -c4 stream for ONE order.
// Write every sphere for the face-opening test, and every pointed disk
// without a direct two-run witness. The other passes consume these records.
#include "map.hpp"

using namespace disks;

// Intersection of *all* nontrivial chordless four-cycles. If there are
// none, the empty intersection denotes the entire vertex set.
// Two nonadjacent sites in the common link of opposite corners give a
// chordless ring. An empty disk on four sites would have a diagonal.
// A singleton shore is equivalent to a common degree-four neighbor.
Sites intersection(const Sphere &s) {
    Sites common = s.all;
    for (int i = 0; i < s.n; ++i) {
        Sites across = s.all & ~s.neighbors[i] & ~(site(i + 1) - 1);
        while (across) {
            int j = take(across);
            Sites middle = s.neighbors[i] & s.neighbors[j];
            if (!(middle & (middle - 1))) continue;
            while (middle) {
                int k = take(middle);
                Sites others = middle & ~s.neighbors[k];
                while (others) {
                    int l = take(others);
                    if (s.four & s.neighbors[i] & s.neighbors[j]
                        & s.neighbors[k] & s.neighbors[l]) continue;
                    common &= site(i) | site(j) | site(k) | site(l);
                    if (!(common & ~s.four) && common != s.all) return 0;
                }
            }
        }
    }
    return common;
}

struct Search {
    int h, r, ord[limit], parent[limit], history[limit], top;
    Sites prev[limit], solution;

    // Build the rim first. Further choices favor many earlier neighbors.
    void order(const Sphere &s, int p) {
        Sites inside = s.all & ~s.neighbors[p] & ~site(p);
        Sites hidden = inside & s.four;
        require(s.independent(hidden), "touching interior stars");
        Sites free = inside ^ hidden;
        r = s.degree[p];
        h = r + popcount(free);
        top = 0;
        Sites built = 0;
        for (int i = 0; i < h; ++i) {
            int x = -1;
            if (i < r) {
                x = s.rotation[p][i];
            } else {
                int best = -1;
                for (Sites u = free; u;) {
                    int y = take(u);
                    int score = 32 * popcount(s.neighbors[y] & built)
                              + popcount(s.neighbors[y] & ~hidden);
                    if (score > best) x = y, best = score;
                }
                free ^= site(x);
            }
            ord[i] = x;
            parent[x] = x;
            prev[x] = built & s.neighbors[x];
            built |= site(x);
        }
    }

    int find(int x) const {
        while (x != parent[x]) x = parent[x];
        return x;
    }

    // No path compression. Undo the successful unions after a branch.
    bool visit(int i, Sites red, int switches) {
        if (i == h) {
            solution = red;
            return true;
        }
        int x = ord[i];
        for (int a = 0; a <= int(i != 0); ++a) {
            int changes = switches;
            if (i && i < r) {
                changes += (a != int(red >> ord[i - 1] & 1));
                if (changes > 2 || (i + 1 == r && changes + a != 2)) continue;
            }
            Sites nbrs = prev[x] & (a ? red : ~red);
            int save = top;
            bool cycle = false;
            while (nbrs) {
                int v = find(take(nbrs));
                if (v == x) {
                    cycle = true;
                    break;
                }
                parent[v] = x;
                history[top++] = v;
            }
            if (!cycle && visit(i + 1, red | (a ? site(x) : 0), changes)) return true;
            while (top > save) {
                int v = history[--top];
                parent[v] = v;
            }
        }
        return false;
    }
};

// Positive certificate check. This routine only sees the original map,
// the apex and a bit vector. It constructs neither a search nor a union-find.
void audit(const Sphere &s, int p, Sites red) {
    int changes = 0;
    for (int i = 0; i < s.degree[p]; ++i) {
        int u = s.rotation[p][i], v = s.rotation[p][(i + 1) % s.degree[p]];
        changes += ((red >> u) ^ (red >> v)) & 1;
    }
    require(changes == 2, "rim colors");
    Sites live = (s.all & ~s.four) | s.neighbors[p];
    live &= ~site(p);
    require(!(red & ~live), "unexpected site");
    for (Sites set : {red, live ^ red}) {
        // Delete leaves until no site remains. A nonempty 2-core is a cycle obstruction.
        while (set) {
            Sites old = set;
            for (Sites u = set; u;) {
                int v = take(u);
                Sites nbrs = s.neighbors[v] & set;
                if (!(nbrs & (nbrs - 1))) set ^= site(v);
            }
            require(old != set, "monochromatic cycle");
        }
    }
}

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    require(argc == 2, "usage: scan ORDER < maps.pc");
    int n = std::stoi(argv[1]);
    require(n >= 6 && n <= limit, "order out of range");
    PlanarInput in;
    in.header();
    Sphere s;
    Search search;
    Bits count = 0, atoms = 0, rooted = 0, lost = 0;
    while (s.read(in, n)) {
        count++;
        Sites ring = intersection(s);
        if (n >= 8 && ring == s.all) {
            require(s.independent(s.four), "touching centers");
            std::cout << "F " << s.code() << '\n';
            ++atoms;
        }
        Sites possible = ring & ~s.four;
        while (possible) {
            int p = take(possible);
            ++rooted;
            search.order(s, p);
            if (search.visit(0, 0, 0)) {
                audit(s, p, search.solution);
            } else {
                ++lost;
                std::cout << "P " << p << ' ' << s.code() << '\n';
            }
        }
    }
    require(count && std::cout.flush().good(), "stream error");
    std::cerr << n << " spheres " << count << " face_tests " << atoms
              << " points " << rooted << " forests " << rooted - lost
              << " expand " << lost << '\n';
}
