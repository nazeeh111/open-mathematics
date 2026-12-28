// A bit of a WordSet stands for an entire input on six wires.
// Cross-check routes.py by scalar cancellation tests and reverse preimages.
// Requires C++17 and the trailing-zero and population-count builtins.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using WordSet = std::uint64_t;
using Profile = std::array<int, 32>;
using Routes = std::vector<std::pair<int, int>>;

void require(bool ok) {
    if (!ok) throw std::runtime_error("inconsistent six-wire calculation");
}

int bit(int i) { return 1 << i; }
WordSet word(int i) { return WordSet{1} << i; }
int first(WordSet x) { return __builtin_ctzll(x); }

WordSet on[6], weight[7], sorted;
struct Row {
    std::array<int, 6> mate{};
    struct Gate {
        int distance;
        WordSet inverted;
    };
    std::vector<Gate> pairs;

    WordSet move(WordSet v, bool backwards = false) const {
        for (auto [d, mask] : pairs) {
            WordSet z = backwards ? ((v >> d) & mask) : ((v & mask) << d);
            v = (v & ~mask) | z;
        }
        return v;
    }

    int scalar(int x) const {
        for (int i = 0; i < 6; ++i) {
            int j = mate[i];
            if (i < j && (x & bit(i)) && !(x & bit(j))) x ^= bit(i) | bit(j);
        }
        return x;
    }
};
std::vector<Row> rows;
std::array<std::vector<WordSet>, 3> covers;

void generate(int free, Row row) {
    if (!free) {
        rows.push_back(row);
        return;
    }
    int i = first(free);
    free ^= bit(i);
    row.mate[i] = i;
    generate(free, row);
    for (int rest = free; rest; rest &= rest - 1) {
        int j = first(rest);
        row.mate[i] = j;
        row.mate[j] = i;
        row.pairs.push_back({bit(j) - bit(i), on[i] & ~on[j]});
        generate(free ^ bit(j), row);
        row.pairs.pop_back();
    }
}

void setup() {
    for (int x = 0; x < 64; ++x) {
        int k = __builtin_popcount(unsigned(x));
        sorted |= word(64 - bit(6 - k));
        weight[k] |= word(x);
        for (int i = 0; i < 6; ++i) if (x & bit(i)) on[i] |= word(x);
    }
    generate(63, Row{});
    require(rows.size() == 76);
    for (const Row &r : rows) for (int x = 0; x < 64; ++x) {
        require(r.move(word(x)) == word(r.scalar(x)));
        require(r.move(word(r.scalar(x)), true) & word(x));
    }
    covers[0] = {sorted};
    for (int h = 1; h <= 2; ++h) {
        std::set<WordSet> all;
        for (const Row &r : rows) for (WordSet v : covers[h-1])
            all.insert(r.move(v, true));
        for (WordSet v : all) {
            if (std::none_of(all.begin(), all.end(), [=](WordSet z) {
                    return z != v && !(v & ~z);
                })) covers[h].push_back(v);
        }
    }
}

using Schedule = std::array<const Row *, 5>;

// Check that a single diagram suffices for the last exceptional family.
// With three complete first pairs there are six permutations of the pairs.
bool standard_form(const Schedule &q) {
    const std::array<std::string, 5> expected = {
        "103254", "034125", "452301", "240513", "021435"
    };
    if (q[0]->pairs.size() != 3) return false;
    std::array<int, 3> p{0, 1, 2};
    do {
        std::array<int, 6> label{};
        int which = 0;
        for (int i = 0; i < 6; ++i) if (i < q[0]->mate[i]) {
            label[i] = 2 * p[which++];
            label[q[0]->mate[i]] = label[i] + 1;
        }
        bool ok = true;
        for (int t = 0; t < 5 && ok; ++t) {
            std::string s = "012345";
            for (int i = 0; i < 6; ++i) {
                int j = q[t]->mate[i];
                if (i >= j) continue;
                std::swap(s[label[i]], s[label[j]]);
                if (label[i] > label[j]) std::swap(label[i], label[j]);
            }
            ok = s == expected[t];
        }
        if (ok) {
            for (int i = 0; i < 6; ++i) require(label[i] == i);
            return true;
        }
    } while (std::next_permutation(p.begin(), p.end()));
    return false;
}

struct Enumeration {
    WordSet domain;
    int pairs;
    Schedule q;
    WordSet hit[5][6], success[5][6];
    std::map<Profile, int> counts;
    std::map<Routes, std::vector<Schedule>> by_route;
    std::vector<Profile> maximal;
    int number = 0;

    // The earlier chosen slot takes precedence. At the base case, a support
    // is admissible if every subset of it that belongs to the domain works.
    void slots(int t, int mask, WordSet good, Profile &v) {
        if (t < 0) {
            WordSet supports = good | ~domain | word(0);
            for (int i = 0; i < 6; ++i)
                supports &= ~on[i] | (supports << bit(i));
            for (int k = 6; k > v[mask]; --k) if (supports & weight[k]) {
                v[mask] = k;
                break;
            }
            return;
        }
        slots(t-1, mask, good, v);
        for (int i = 0; i < 6; ++i) if (q[t]->mate[i] == i && hit[t][i]) {
            WordSet revised = (good & ~hit[t][i]) | success[t][i];
            slots(t-1, mask | bit(t), revised, v);
        }
    }

    int route(int i, bool high) const {
        int mask = 0;
        for (int t = 0; t < 5; ++t) {
            int j = q[t]->mate[i];
            if (i == j) mask |= bit(t);
            i = high ? std::max(i, j) : std::min(i, j);
        }
        require(i == (high ? 5 : 0));
        return mask;
    }

    void inspect() {
        ++number;
        Routes list;
        for (int i = 2*pairs; i < 6; ++i)
            list.emplace_back(route(i, false), route(i, true));
        std::sort(list.begin(), list.end());
        by_route[list].push_back(q);
        for (int t = 0; t < 5; ++t) {
            for (int i = 0; i < 6; ++i) {
                if (q[t]->mate[i] != i) continue;
                hit[t][i] = success[t][i] = 0;
                for (WordSet v = domain & ~word(0); v; v &= v-1) {
                    int x = first(v), y = x;
                    for (int s = 0; s < t; ++s) y = q[s]->scalar(y);
                    if (!(y & bit(i))) continue;
                    hit[t][i] |= word(x);
                    y ^= bit(i);
                    // All other comparisons at the chosen time still run.
                    for (int s = t; s < 5; ++s) y = q[s]->scalar(y);
                    int k = __builtin_popcount(unsigned(x));
                    if (y == 64 - bit(7-k)) success[t][i] |= word(x);
                }
            }
        }
        Profile v{};
        slots(4, 0, 0, v);
        for (int m = 1; m < 32; ++m) for (int a = m; a; a &= a-1)
            v[m] = std::max(v[m], v[m ^ bit(first(a))]);
        ++counts[v];
    }

    void visit(WordSet image, int left) {
        if (!left) {
            if (image == sorted) inspect();
            return;
        }
        if (left <= 2 && std::none_of(covers[left].begin(), covers[left].end(),
            [=](WordSet x) { return !(image & ~x); })) return;
        for (const Row &r : rows) {
            q[5-left] = &r;
            visit(r.move(image), left-1);
        }
    }

    void run(int ordered) {
        pairs = ordered;
        domain = ~WordSet{0};
        if (pairs) domain &= ~(on[0] & ~on[1]);
        visit(domain, 5);
        for (const auto &entry : counts) {
            const Profile &p = entry.first;
            bool keep = true;
            for (const auto &other : counts) {
                const Profile &r = other.first;
                if (p != r && std::equal(p.begin(), p.end(), r.begin(),
                                         [](int x, int y) { return x <= y; })) {
                    keep = false;
                    break;
                }
            }
            if (keep) maximal.push_back(p);
        }
        std::cout << "internal " << pairs << " count " << number
                  << " mid " << by_route.size() << " distinct " << counts.size()
                  << " maximal " << maximal.size() << '\n';
        for (const Profile &v : maximal) {
            for (int x : v) std::cout << x;
            std::cout << " " << counts.at(v) << '\n';
        }
    }
};
Enumeration table[2];

void combine(int a, int b, int c) {
    std::map<int, int> scores;
    int exceptional = 0;
    for (const auto &[r, circuits] : table[b].by_route) {
        int best = 0;
        for (const Profile &x : table[a].maximal) {
            for (const Profile &y : table[c].maximal) {
                int upper = 12;
                for (auto [u, v] : r) upper = std::min(upper, x[u] + y[v]);
                best = std::max(best, upper);
                if (a || b || c || upper < 5) continue;
                const Routes expected{{18,20}, {18,20}, {20,18}, {20,18}, {20,20}, {20,20}};
                require(r == expected);
                for (const auto &p : {x, y}) {
                    std::string s;
                    for (int v : p) s.push_back(char('0' + v));
                    require(s == "00112233001122331122334411223344");
                }
            }
        }
        if (!a && !b && !c && best >= 5) {
            for (const Schedule &q : circuits) {
                require(standard_form(q));
                ++exceptional;
            }
        }
        scores[best] += int(circuits.size());
    }
    int bound = scores.rbegin()->first;
    require(bound < 7);
    std::cout << a << b << c << " maximum " << bound;
    for (auto [s, count] : scores) std::cout << " " << s << ":" << count;
    std::cout << '\n';
    if (!a && !b && !c) {
        require(exceptional == 90);
        std::cout << "Exceptional family of " << exceptional << " schedules\n";
    }
}
} // namespace

int main() {
    setup();
    table[0].run(0);
    table[1].run(1);
    combine(0, 0, 0);
    combine(1, 0, 0);
    combine(0, 1, 0);
}
