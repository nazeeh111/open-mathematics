// Count every one-hole cycle by complements of perfect matchings.
// Usage: ./negative catalogue.txt single.txt [--list]
// --list also prints the candidate link count for each opening.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Rotation = std::array<int, 3>;
using Table = std::vector<std::array<Mask, 3>>;
Mask bit(int v) { return Mask{1} << v; }
void check(bool ok, const char* error) {
    if (!ok) throw std::runtime_error(error);
}

struct Counts {
    long long graphs = 0, openings = 0, words = 0, entries = 0;
    long long full = 0, holed = 0, cycles = 0, empty = 0;
    void print(const std::string& order) const {
        std::cout << order << ' ' << graphs << ' ' << openings << ' '
                  << full << ' ' << holed << ' ' << cycles << ' '
                  << words << ' ' << entries << ' ' << empty << '\n';
    }
};

struct Audit {
    int n;
    std::vector<Rotation> adj;
    std::vector<int> mate;
    Table possible, witnessed;
    Counts stats;

    explicit Audit(int order, std::istream& row) :
        n(order), adj(n), mate(n, -1), possible(n), witnessed(n) {
        for (int v = 0; v < n; ++v) {
            std::set<int> seen;
            for (int& w : adj[v]) {
                check((row >> w) && w >= 0 && w < n && w != v &&
                      seen.insert(w).second, "bad cubic row");
            }
        }
        row >> std::ws;
        check(row.eof(), "extra adjacency data");
        for (int v = 0; v < n; ++v)
            for (int w : adj[v]) slot(w, v);
    }

    int slot(int v, int w) const {
        for (int k = 0; k < 3; ++k) if (adj[v][k] == w) return k;
        throw std::runtime_error("missing reverse dart");
    }

    // At every retained node exactly one incident link, to mate[v],
    // is absent. Count the nodes on the cycle through the first node.
    bool spanning(int hole) const {
        const int first = (hole == 0 ? 1 : 0);
        int prev = -1, v = first, count = 0;
        do {
            int w = -1;
            for (int u : adj[v]) if (u != prev && u != mate[v]) w = u;
            check(w >= 0 && w != hole && ++count <= n, "bad complement");
            prev = v;
            v = w;
        } while (v != first);
        return count == n - (hole >= 0);
    }

    void record(int h, Table& table) const {
        for (int f = 0; f < n; ++f)
            if (f != h) table[f][slot(f, mate[f])] |= bit(h);
    }

    // Each matching has a unique partner for the chosen unmatched node.
    void enumerate(int hole) {
        int v = -1, best = 4;
        for (int x = n-1; x >= 0; --x) if (mate[x] < 0) {
            int d = 0;
            for (int y : adj[x]) if (mate[y] < 0) ++d;
            if (d == 0) return;
            if (d < best) { best = d; v = x; }
        }
        if (v < 0) {
            if (hole < 0) {
                ++stats.full;
                check(!spanning(hole), "Hamiltonian original graph");
            } else {
                ++stats.holed;
                if (spanning(hole)) {
                    ++stats.cycles;
                    record(hole, possible);
                }
            }
            return;
        }
        for (int w : adj[v]) if (mate[w] < 0) {
            mate[v] = w;
            mate[w] = v;
            enumerate(hole);
            mate[v] = mate[w] = -1;
        }
    }

    void exhaustive() {
        enumerate(-1);
        for (int h = 0; h < n; ++h) {
            // h is absent and its neighbors have two forced links.
            // The remaining nodes must be perfectly matched.
            mate[h] = h;
            for (int v : adj[h]) mate[v] = h;
            enumerate(h);
            mate[h] = -1;
            for (int v : adj[h]) mate[v] = -1;
        }
    }

    void read_words(std::istream& row) {
        // Number the orbits of directed links under the successor rule.
        // The two sides of link k at v have labels k and k+1 at v.
        std::vector<Rotation> site(n);
        int sites = 0;
        for (int i = 0; i < 3*n; ++i) {
            if (site[i/3][i%3]) continue;
            ++sites;
            int j = i, length = 0;
            do {
                int a = j/3, k = j%3, b = adj[a][k];
                check(!site[a][k], "bad orbit");
                site[a][k] = sites;
                ++length;
                j = 3*b + (slot(b, a)+1)%3;
            } while (j != i);
            check(length >= 4, "short face");
        }
        check(sites == n/2+2, "wrong face count");
        Mask last = 0;
        while (!(row >> std::ws).eof()) {
            Mask word;
            check((row >> word) && word > last && word < bit(sites) &&
                  !(word & 1), "bad color word");
            last = word;
            ++stats.words;
            int h = -1;
            for (int v = 0; v < n; ++v) {
                int unused = 0;
                for (int k = 0; k < 3; ++k) {
                    int a = site[v][k]-1, b = site[v][(k+1)%3]-1;
                    if (((word >> a) & 1) == ((word >> b) & 1)) {
                        mate[v] = adj[v][k];
                        ++unused;
                    }
                }
                if (unused == 3) {
                    check(h < 0, "multiple omissions");
                    h = v;
                } else check(unused == 1, "bad color degree");
            }
            check(h >= 0, "no omission");
            for (int v = 0; v < n; ++v) if (v != h) {
                for (int w : adj[v])
                    check((mate[v] == w) == (w == h || mate[w] == v),
                          "asymmetric complement");
            }
            check(spanning(h), "multiple cycles");
            record(h, witnessed);
        }
        check(witnessed == possible, "incomplete or spurious omission table");
    }

    int candidates(int f) {
        // For each of the three turns one of u,v must be deletable.
        for (Mask holes : possible[f]) {
            check(holes != 0, "turn with no single omission");
            for (; holes; holes &= holes-1) ++stats.entries;
        }
        int count = 0;
        for (int u = 0; u < n; ++u) if (u != f)
            for (int v : adj[u]) if (u < v && v != f) {
                const Mask ends = bit(u) | bit(v);
                bool ok = true;
                for (Mask holes : possible[f]) if (!(holes & ends)) ok = false;
                if (ok) ++count;
            }
        if (count == 0) ++stats.empty;
        return count;
    }
};
} // namespace

int main(int argc, char** argv) try {
    check(argc == 3 || (argc == 4 && std::string(argv[3]) == "--list"),
          "usage: ./negative catalogue.txt single.txt [--list]");
    std::ifstream graphs(argv[1]), words(argv[2]);
    check(graphs && words, "cannot open input");
    std::map<int, Counts> rows;
    std::set<std::pair<int, int>> keys;
    std::string line, colors;
    while (std::getline(graphs, line)) {
        check(bool(std::getline(words, colors)), "missing word row");
        std::istringstream g(line), w(colors);
        int id, n, label, order;
        check((g >> id >> n) && (w >> label >> order) &&
              id == label && n == order && id > 0 && n >= 4 &&
              n <= 62 && n%2 == 0 && keys.emplace(n, id).second,
              "bad or duplicate graph key");
        Audit a(n, g);
        a.exhaustive();
        a.read_words(w);
        for (int f = 0; f < n; ++f) {
            int size = a.candidates(f);
            if (argc == 4 || !size)
                std::cout << "opening " << id << ' ' << n << ' '
                          << f << ' ' << size << '\n';
        }
        for (int order_key : {0, n}) {
            Counts& r = rows[order_key];
            ++r.graphs;
            r.openings += n;
            r.full += a.stats.full;
            r.holed += a.stats.holed;
            r.cycles += a.stats.cycles;
            r.words += a.stats.words;
            r.entries += a.stats.entries;
            r.empty += a.stats.empty;
        }
    }
    check(graphs.eof() && !std::getline(words, colors) && words.eof(),
          "trailing rows or read error");
    check(rows[0].graphs == 207 && rows[0].openings == 10252, "wrong size");
    std::cout << "n graphs openings full_matchings holed_matchings "
                 "holed_cycles words turn_hole_pairs no_candidate\n";
    for (const auto& p : rows) if (p.first)
        p.second.print(std::to_string(p.first));
    rows[0].print("total");
} catch (const std::exception& e) {
    std::cerr << "verification failed: " << e.what() << '\n';
    return 1;
}
