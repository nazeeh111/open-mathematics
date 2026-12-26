// Replace every hidden star in a P record by all small labelled disks.
// Search for a deletion tree for each expansion. The proof checker
// (proof.hpp) gets just that tree and the expanded list of triangles.
#include "proof.hpp"
#include <fstream>
#include <set>
#include <unordered_map>

using namespace disks;
using std::string;

struct Solver {
    int n, p, m;
    Bits incident[limit], edges[limit], sides[max_faces], dual[max_faces];
    Bits pair[max_edges], allowed, all;
    int lo[max_edges], hi[max_edges], capacity[limit];
    int budget, steps, nodes;
    std::unordered_map<Bits, vector<int>> cache;

    void init(const Surface &tri, int order, int root) {
        n = order;
        p = root;
        require(n <= limit && (int) tri.size() == 2 * n - 4, "expansion size");
        all = bit(tri.size()) - 1;
        int id[limit][limit] = {};
        for (int i = 0; i < n; ++i) {
            incident[i] = edges[i] = 0;
            capacity[i] = -4;
        }
        m = 0;
        Bits keep = 0;
        for (int j = 0; j < (int) tri.size(); ++j) {
            Sites f = tri[j];
            require(popcount(f) == 3 && f < site(n), "patch triangle");
            sides[j] = dual[j] = 0;
            for (Sites set = f; set;) {
                int a = take(set);
                incident[a] |= bit(j);
                Sites side = f ^ site(a);
                int u = take(side), v = take(side);
                if (!id[u][v]) {
                    require(m < max_edges, "edge limit");
                    pair[m] = 0;
                    lo[m] = u;
                    hi[m] = v;
                    edges[u] |= bit(m);
                    edges[v] |= bit(m);
                    ++capacity[u];
                    ++capacity[v];
                    id[u][v] = ++m;
                }
                int e = id[u][v] - 1;
                sides[j] |= bit(e);
                pair[e] |= bit(j);
                if (a == p) keep |= bit(e);
            }
        }
        require(m == 3 * n - 6, "wrong edge count");
        for (int i = 0; i < n; ++i) {
            require(capacity[i] >= 0, "degree below four");
            if (!capacity[i]) keep |= edges[i];
        }
        allowed = (bit(m) - 1) & ~keep;
        for (int e = 0; e < m; ++e) {
            Bits two = pair[e];
            require(popcount(two) == 2, "invalid expansion");
            int a = take(two), b = take(two);
            dual[a] |= bit(b);
            dual[b] |= bit(a);
        }
    }

    // After removing the first vertex of the sought path, any vertices
    // of degree one in the residual graph must again serve as ends.
    bool visit(Bits left, Bits possible, Bits leaves, vector<int> &order) {
        if (!left) return true;
        if (--steps < 0 || popcount(leaves) > 2) return false;
        if (popcount(leaves) == 2) possible &= leaves;
        while (possible) {
            int a = take(possible);
            Bits rest = left ^ bit(a), next = rest & dual[a];
            if (rest && !next) continue;
            Bits ends = rest & leaves;
            for (Bits set = next; set;) {
                int b = take(set);
                if (popcount(dual[b] & rest) <= 1) ends |= bit(b);
            }
            if (visit(rest, next, ends, order)) {
                order.push_back(a);
                return true;
            }
        }
        return false;
    }

    const vector<int> &proposal(Bits left) {
        auto [it, fresh] = cache.try_emplace(left);
        auto &order = it->second;
        if (fresh) {
            Bits start = 0, leaves = 0;
            for (Bits set = left; set;) {
                int x = take(set);
                int d = popcount(dual[x] & left);
                if (d == 1) leaves |= bit(x);
                if (d == 2) start |= bit(x);
            }
            if (leaves) start = leaves & -leaves;
            if (!start) start = left;
            steps = budget;
            visit(left, start, leaves, order);
        }
        return order;
    }

    bool extend(Bits del, Bits free, Proof &result) {
        if (++nodes > 200000) return false;
        int best = max_edges + 1;
        Bits fork = 0;
        for (int i = 1; i <= n; ++i) {
            int v = (p + i) % n;
            Bits closed = incident[v], prev;
            do {
                prev = closed;
                for (Bits set = del; set;) {
                    int e = take(set);
                    if (closed & pair[e]) closed |= pair[e];
                }
            } while (prev != closed);
            Bits boundary = 0;
            for (Bits set = closed; set;) boundary ^= sides[take(set)];
            boundary &= free;
            if (popcount(boundary) >= best) continue;
            const auto &path = proposal(all ^ closed);
            if (path.empty()) continue;
            result.apex = v;
            result.path = path;
            fork = boundary;
            best = popcount(fork);
            if (!fork) break;
        }
        if (best > max_edges) return false;
        result.child.resize(best);
        int i = 0;
        while (fork) {
            int e = take(fork), u = lo[e], v = hi[e];
            result.branch.push_back(site(u) | site(v));
            free ^= bit(e);
            Bits next = free;
            if (!--capacity[u]) next &= ~edges[u];
            if (!--capacity[v]) next &= ~edges[v];
            bool ok = extend(del | bit(e), next, result.child[i++]);
            ++capacity[u];
            ++capacity[v];
            if (!ok) return false;
        }
        return true;
    }

    Proof solve(const Surface &tri, int order, int root) {
        init(tri, order, root);
        for (int b : {3000, 100000}) {
            nodes = 0;
            budget = b;
            cache.clear();
            Proof result;
            if (extend(0, allowed, result)) return result;
        }
        throw std::runtime_error("no verified deletion tree");
    }
};

Surface triangles(const Sphere &s) {
    Surface result;
    for (auto [a, b, c] : s.triangles()) result.push_back(site(a) | site(b) | site(c));
    return result;
}

Sites translate(Sites f, const array<int, limit> &id) {
    Sites t = 0;
    while (f) {
        int v = id[take(f)];
        require(v >= 0 && v < limit, "patch label");
        t |= site(v);
    }
    return t;
}

using Library = array<std::set<Surface>, limit - 16 + 1>;

Library catalog(const string &file) {
    std::ifstream in(file);
    require(bool(in), "missing patch library");
    Library disks;
    int n, count[12] = {};
    string word;
    Sphere s;
    while (in >> n) {
        require(n >= 6 && n <= 11 && bool(in >> word), "library record");
        s.parse(word);
        require(n == s.n, "library order");
        ++count[n];
        auto tri = triangles(s);
        for (Sites set = s.four; set;) {
            int x = take(set);
            // All eight identifications. For duplicate suppression only,
            // put interior sites in discovery order, then sort triangles.
            for (int a = 0; a < 4; ++a) {
                for (int dir : {1, 3}) {
                    array<int, limit> id;
                    id.fill(-1);
                    vector<int> list;
                    for (int k = 0; k < 4; ++k) {
                        int y = s.rotation[x][(a + k * dir) % 4];
                        id[y] = k;
                        list.push_back(y);
                    }
                    for (int i = 0; i < (int) list.size(); ++i) {
                        for (int j = 0; j < i; ++j) {
                            Sites uv = site(list[i]) | site(list[j]);
                            for (Sites f : tri) {
                                if ((f & uv) != uv || (f & site(x))) continue;
                                int w = std::countr_zero(f ^ uv);
                                if (id[w] >= 0) continue;
                                id[w] = (int) list.size();
                                list.push_back(w);
                            }
                        }
                    }
                    require((int) list.size() == n - 1, "incomplete relabeling");
                    Surface disk;
                    for (Sites f : tri) {
                        if (!(f & site(x))) disk.push_back(translate(f, id));
                    }
                    std::sort(disk.begin(), disk.end());
                    disks[n - 6].insert(disk);
                }
            }
        }
    }
    require(in.eof() && !in.bad(), "invalid library");
    const int totals[] = {1, 1, 2, 4, 10, 25};
    const unsigned sizes[] = {1, 2, 6, 22, 91, 408};
    for (int i = 0; i <= 5; ++i) {
        require(count[i + 6] == totals[i] && disks[i].size() == sizes[i], "disk census");
    }
    return disks;
}

struct Expansions {
    Library lib;
    Solver solver;
    Sphere s;
    int p;
    Bits trials[limit + 1] = {}, nodes = 0;
    int largest = 0;

    void visit(Surface &tri, int n, Sites holes) {
        if (!holes) {
            Proof tree = solver.solve(tri, n, p);
            Verify verifier(tri, n, p);
            verifier.check(tree);
            nodes += verifier.nodes;
            largest = std::max(largest, verifier.nodes);
            ++trials[n];
            return;
        }
        int x = take(holes);
        auto saved = tri.size();
        for (int e = 0; e <= limit - n; ++e) {
            array<int, limit> id;
            id.fill(-1);
            for (int i = 0; i < 4; ++i) id[i] = s.rotation[x][i];
            id[4] = x;
            for (int j = 0; j < e; ++j) id[j + 5] = n + j;
            for (const auto &patch : lib[e]) {
                for (Sites f : patch) tri.push_back(translate(f, id));
                visit(tri, n + e, holes);
                tri.resize(saved);
            }
        }
    }

    void run(const string &word, int point, int n) {
        s.parse(word);
        p = point;
        require(n == s.n && n >= 16 && n <= limit, "uncovered order");
        require(p >= 0 && p < n && s.degree[p] >= 5, "root");
        Sites holes = s.four & ~s.neighbors[p];
        require(s.independent(holes), "overlapping stars");
        Surface tri;
        for (Sites f : triangles(s)) if (!(f & holes)) tri.push_back(f);
        visit(tri, n, holes);
    }
};

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    require(argc == 3, "usage: expand ORDER library.txt < scan.rows");
    int n = std::stoi(argv[1]);
    Expansions x;
    x.lib = catalog(argv[2]);
    Bits count = 0, skip = 0;
    string tag, word;
    while (std::cin >> tag) {
        if (tag == "F") {
            require(bool(std::cin >> word), "short F record");
            ++skip;
            continue;
        }
        int p = -1;
        require(tag == "P" && bool(std::cin >> p >> word), "short P record");
        ++count;
        try {
            x.run(word, p, n);
        } catch (...) {
            std::cerr << "P " << p << ' ' << word << '\n';
            throw;
        }
    }
    require(std::cin.eof() && !std::cin.bad(), "stream error");
    std::cerr << n << " points " << count << " skipped " << skip
              << " nodes " << x.nodes << " largest " << x.largest << " expanded";
    for (int j = 16; j <= limit; ++j) std::cerr << ' ' << x.trials[j];
    std::cerr << '\n';
}
