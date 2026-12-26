// Independent coverage check. Fix the adjacent first pairs and
// enumerate all partial matchings in row two, including repetitions.
// Diagram keys below do not use the path-word grammar in openings.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Row = std::array<int, 16>;
using Count = std::uint64_t;
void check(bool ok) {
    if (!ok) throw std::runtime_error("coverage mismatch");
}

struct Diagram {
    int n;
    Row first{}, second{};

    // Exclude only the cases handled by the elementary reductions.
    bool retained() const {
        int low = 0, high = 0, raw = 0;
        int smallest = -1, largest = -1;
        for (int i = 0; i < n; ++i) {
            if (second[i] != i) {
                if (second[i] == first[i]) return false;
                continue;
            }
            if (first[i] == i) ++raw;
            else if (i < first[i]) { ++low; smallest = i; }
            else { ++high; largest = i; }
        }
        if (raw && low+high) return false;
        if (low && high &&
            !(low == 1 && high == 1 && first[smallest] == largest))
            return false;
        for (int i = 0; i < n; ++i) {
            // A four-vertex path starts and ends at ports free in row two.
            int a = first[i], b = second[a], c = first[b];
            if (second[i] == i && i != a && a != b && b != c && second[c] == c)
                return false;
        }
        return true;
    }

    // Encode the component by the full traversal, including the edge
    // colours and the orientation at every vertex. For paths try both
    // ends. For cycles try every rotation starting with a first edge.
    std::string signature() const {
        int unused = (1<<n)-1;
        std::vector<std::string> components;
        while (unused) {
            int k = __builtin_ctz(unsigned(unused));
            int part = 1<<k, todo = part;
            while (todo) {
                int i = __builtin_ctz(unsigned(todo));
                todo &= todo-1;
                int add = ((1<<first[i]) | (1<<second[i])) & ~part;
                part |= add;
                todo |= add;
            }
            unused &= ~part;
            int ends = 0;
            for (int r = part; r; r &= r-1) {
                int i = __builtin_ctz(unsigned(r));
                if (i == first[i] || i == second[i]) ends |= 1<<i;
            }
            std::string best;
            for (int r = ends ? ends : part; r; r &= r-1) {
                int i = __builtin_ctz(unsigned(r));
                bool first_edge = first[i] != i;
                std::string code = ends ? "P" : "O";
                int seen = 0;
                while (!(seen & (1<<i))) {
                    seen |= 1<<i;
                    code += i == first[i] ? 'u' : (i < first[i] ? 'l' : 'r');
                    int j = first_edge ? first[i] : second[i];
                    if (j == i) break;
                    code += first_edge ? 'A' : 'B';
                    i = j;
                    first_edge = !first_edge;
                }
                check(seen == part);
                if (best.empty() || code < best) best = code;
            }
            components.push_back(best);
        }
        std::sort(components.begin(), components.end());
        std::string answer;
        for (const auto& name : components) answer += name + "/";
        return answer;
    }

    void read(const std::string& key) {
        check(key.size() == 2*std::size_t(n));
        int raw = 0;
        for (int i = 0; i < n; ++i) {
            first[i] = key[i]-'A';
            second[i] = key[i+n]-'A';
            raw += first[i] == i;
        }
        for (int i = 0; i < n; ++i) {
            check(first[i] >= 0 && first[i] < n && first[first[i]] == i);
            check(second[i] >= 0 && second[i] < n && second[second[i]] == i);
        }
        check(raw == n%2 && retained());
    }
};

struct CountAll {
    Diagram opening;
    std::set<std::string> found;
    Count tested = 0, left = 0;
    void visit(int free) {
        if (!free) {
            ++tested;
            if (opening.retained()) {
                ++left;
                found.insert(opening.signature());
            }
            return;
        }
        int i = __builtin_ctz(unsigned(free));
        free ^= 1<<i;
        opening.second[i] = i;
        visit(free);
        for (int q = free; q; q &= q-1) {
            int j = __builtin_ctz(unsigned(q));
            opening.second[i] = j;
            opening.second[j] = i;
            visit(free ^ (1<<j));
        }
    }
    void run(int n) {
        opening.n = n;
        for (int i = 0; i < n; ++i)
            opening.first[i] = (i^1) < n ? (i^1) : i;
        visit((1<<n)-1);
        Count a = 1, b = 1;
        for (int k = 2; k <= n; ++k) {
            Count c = b + (k-1)*a;
            a = b;
            b = c;
        }
        check(tested == b);
    }
};
// Check the punctures on all 16-port diagrams with a perfect first
// matching, even those with incomplete second rows. A repeated edge
// would be idle, so it can be deleted.
struct Punctures {
    std::set<std::string> feasible, seen, normalized;
    std::set<std::string> survivors[2], accepted[2], possible, incomplete;
    int scores[2][9]{};

    bool allowed(Diagram& d) const {
        if (d.retained()) return feasible.count(d.signature());
        bool move = false;
        for (int i = 0; i < d.n; ++i) if (d.second[i] == i)
            for (int j = i+1; j < d.n; ++j) if (d.second[j] == j) {
                int a = d.first[i], b = d.first[j];
                if (a == j) continue;
                if (a != i && b != j && (a<i) == (b<j) && d.second[a] != b)
                    continue;
                move = true;
                d.second[i] = j;
                d.second[j] = i;
                bool ok = allowed(d);
                d.second[i] = i;
                d.second[j] = j;
                if (!ok) return false;
            }
        check(move);
        return true;
    }

    bool test(const Diagram& d, int x) const {
        Diagram z;
        z.n = d.n-1;
        auto erase = [x](const Row& row, Row& out) {
            int j = 0;
            for (int i = 0; i < 16; ++i) if (i != x) {
                int k = row[i] == x ? i : row[i];
                out[j++] = k - int(k>x);
            }
        };
        erase(d.first, z.first);
        erase(d.second, z.second);
        return allowed(z);
    }

    void visit(Diagram& d) {
        const auto key = d.signature();
        if (!seen.insert(key).second) return;
        bool keep = d.retained();
        if (keep) normalized.insert(key);
        for (int side : {0,1}) {
            int count = 0;
            for (int x = side; x < 16; x += 2) count += test(d,x);
            if (keep) ++scores[side][count];
            if (count == 8) {
                if (keep) accepted[side].insert(key);
                survivors[side].insert(key);
            }
        }
        // Expand every free pair from this representative. Isomorphisms
        // transport each possible addition, so one visit per key suffices.
        for (int i = 0; i < 16; ++i) if (d.second[i] == i)
            for (int j = i+1; j < 16; ++j) if (d.second[j] == j && d.first[i] != j) {
                d.second[i] = j;
                d.second[j] = i;
                visit(d);
                d.second[i] = i;
                d.second[j] = j;
            }
    }

    void shapes(const Diagram& d) {
        possible.insert(d.signature());
        // Remove any nonempty subset of the minima edges in 4-cycles.
        std::vector<int> indices;
        for (int i = 0; i < d.n; ++i) {
            int j = d.second[i];
            if (i < j && i < d.first[i] && j < d.first[j] &&
                d.second[d.first[i]] == d.first[j]) indices.push_back(i);
        }
        for (int mask = 1; mask < (1 << indices.size()); ++mask) {
            Diagram r = d;
            for (int k = mask; k; k &= k-1) {
                int i = indices.at(__builtin_ctz(unsigned(k)));
                int j = d.second[i];
                r.second[i] = i;
                r.second[j] = j;
            }
            incomplete.insert(r.signature());
        }
    }

    void run(const std::set<std::string>& targets) {
        check(feasible.size() == 6 && possible.size() == 3 && incomplete.size() == 6);
        Diagram d;
        d.n = 16;
        for (int i = 0; i < 16; ++i) {
            d.first[i] = i^1;
            d.second[i] = i;
        }
        visit(d);
        check(normalized == targets && accepted[0] == possible && accepted[1].empty());
        auto expected = possible;
        expected.insert(incomplete.begin(), incomplete.end());
        check(survivors[0] == expected && survivors[1].empty());
        std::cout << "punctures " << seen.size() << ' '
                  << survivors[0].size() << ' ' << survivors[1].size() << std::endl;
        for (int side : {0,1}) {
            std::cout << side;
            for (int x : scores[side]) std::cout << ' ' << x;
            std::cout << std::endl;
        }
    }
};
}

int main() {
    std::set<std::string> given[17];
    Punctures pins;
    std::string tag, key;
    int n, feasible;
    while (std::cin >> tag) {
        check(bool(std::cin >> n >> feasible >> key));
        check(n >= 13 && n <= 16 && (feasible == 0 || (n == 15 && feasible == 1)));
        Diagram d;
        d.n = n;
        d.read(key);
        check(given[n].insert(d.signature()).second);
        if (feasible) pins.feasible.insert(d.signature());
        if (tag == "16.192" || tag == "16.193" || tag == "16.223")
            pins.shapes(d);
    }
    check(std::cin.eof());
    pins.run(given[16]);
    for (int w : {13,14,15,16}) {
        CountAll census;
        census.run(w);
        check(given[w] == census.found);
        std::cout << w << ' ' << census.tested << ' ' << census.left
                  << ' ' << census.found.size() << std::endl;
    }
}
