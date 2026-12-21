// Enumerate timed comparison networks by first encounters.
// A successful search leaf represents every matching of the still-open slots.
// The other method, used in the verifier, simulates a single input at a time.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int max_n = 9, max_d = 7;
using Bits = unsigned;
using Count = std::uint64_t;
using Trace = std::array<Bits, max_d + 1>;

void require(bool v) {
    if (!v) throw std::runtime_error("invalid encounter enumeration");
}

Bits bit(int k) { return Bits{1} << k; }
int first(Bits x) { return __builtin_ctz(x); }  // x is nonzero

struct Row {
    Bits used = 0;
    Bits gate[max_n]{}, banned[max_n]{};

    void add(int i, int j) {
        Bits pair = bit(i) | bit(j);
        require(i < j && !(used & pair) && !(banned[i] & bit(j)));
        gate[i] = bit(j);
        used |= pair;
    }

    void remove(int i, int j) {
        require(gate[i] == bit(j));
        gate[i] = 0;
        used ^= bit(i) | bit(j);
    }

    Bits run(Bits x) const {
        for (int i = 0; i < max_n; ++i)
            if (gate[i] && (x & bit(i)) && !(x & gate[i])) x ^= bit(i) | gate[i];
        return x;
    }
};

struct Input { Bits x, below, above, swapped; };
struct Option { int time, i, j; bool fixed; };

struct Census {
    int n, d;
    Bits all;
    std::vector<Input> tests;
    Trace states[1 << max_n]{};
    Row layer[max_d];
    Count leaves = 0, count = 0, nodes = 0, dead = 0;
    bool list, proof, core = false;

    // Apply the two fixed layers to each square and keep one square per
    // previously unseen vertex. A sorted vertex always maps to itself.
    void project(const std::string& prefix) {
        Row in[2];
        require(int(prefix.size()) == 2*n);
        for (int t = 0; t < 2; ++t) {
            for (int i = 0; i < n; ++i) {
                int j = prefix[t*n+i]-'0';
                require(0 <= j && j < n && prefix[t*n+j]-'0' == i);
                if (i < j) in[t].add(i, j);
            }
        }
        auto image = [&](Bits x) { return in[1].run(in[0].run(x)); };
        bool reached[1 << max_n]{};
        for (int i = 0; i <= n; ++i) reached[bit(n)-bit(i)] = true;
        std::vector<Input> out;
        for (auto w : tests) {
            Bits x = image(w.x);
            if (reached[x]) continue;
            Bits a = image(w.below), b = image(w.above), c = image(w.swapped);
            require(reached[a] && reached[b] && reached[c] && c != x);
            require((a & x) == a && (b & x) == x && (x ^ c) == (a ^ b));
            reached[x] = true;
            out.push_back({x, a, b, c});
        }
        tests.swap(out);
        core = true;
    }

    Census(int width, int depth, int opening, bool emit, bool refute)
        : n(width), d(depth), all(bit(width)-1), list(emit), proof(refute) {
        require(2 <= n && n <= max_n && 1 <= d && d <= max_d);
        require(-1 <= opening && opening <= n/2);
        if (opening >= 0) {
            for (int i = 0; i < 2*opening; i += 2) layer[0].add(i, i+1);
            layer[0].used = all;  // prescribe the entire row, including its idle wires
        }
        for (int i = 0; i <= n; ++i) {
            Bits x = bit(n)-bit(i);
            states[x].fill(x);
        }
        // Increasing last zero, then decreasing first one, then increasing word.
        for (int j = 1; j < n; ++j)
            for (int i = j-1; i >= 0; --i)
                for (Bits a = 0; a < bit(j-i-1); ++a) {
                    Bits x = (bit(n)-bit(j+1)) | bit(i) | (a << (i+1));
                    if (opening >= 0 && layer[0].run(x) != x) continue;
                    tests.push_back({x, x ^ bit(i), x ^ bit(j), x ^ bit(i) ^ bit(j)});
                }
    }

    std::string code(int t) const {
        std::string s;
        for (int i = 0; i < n; ++i) s += char('0'+i);
        for (int i = 0; i < n; ++i)
            if (Bits j = layer[t].gate[i]) std::swap(s[i], s[first(j)]);
        return s;
    }

    void match(int t, Bits free, const std::string& prefix) {
        if (!free) {
            auto next = list ? prefix + code(t) : prefix;
            if (t+1 == d) {
                ++count;
                if (list) std::cout << next << '\n';
            } else match(t+1, all & ~layer[t+1].used, next);
            return;
        }
        int i = first(free);
        free ^= bit(i);
        match(t, free, prefix);
        for (Bits y = free & ~layer[t].banned[i]; y; y &= y-1) {
            int j = first(y);
            layer[t].add(i, j);
            match(t, free ^ bit(j), prefix);
            layer[t].remove(i, j);
        }
    }

    void walk(std::size_t k) {
        while (k < tests.size()) {
            auto w = tests[k++];
            const auto& low = states[w.below];
            const auto& high = states[w.above];
            const auto& other = states[w.swapped];
            Option options[max_d];
            int len = 0;
            for (int t = 0; t < d; ++t) {
                Bits pair = high[t] ^ low[t];
                require(__builtin_popcount(pair) == 2);
                int i = first(pair), j = first(pair & (pair-1));
                const Row& r = layer[t];
                if (r.gate[i] == bit(j)) {
                    options[len++] = {t, i, j, true};
                    break;
                }
                if (!(r.used & pair) && !(r.banned[i] & bit(j)))
                    options[len++] = {t, i, j, false};
            }
            auto fill = [&](int meet) {
                for (int u = 0; u <= d; ++u)
                    states[w.x][u] = other[u] ^ (u <= meet ? low[u] ^ high[u] : 0);
            };
            if (len == 1 && options[0].fixed) {
                fill(options[0].time);
                continue;
            }
            ++nodes;
            if (proof) {
                std::cout.put(char(w.x & 255));
                std::cout.put(char(w.x >> 8));
            }
            if (!len) ++dead;
            for (int q = 0; q < len; ++q) {
                auto [t, i, j, fixed] = options[q];
                if (!fixed) layer[t].add(i, j);
                fill(t);
                walk(k);
                if (!fixed) {
                    layer[t].remove(i, j);
                    layer[t].banned[i] |= bit(j);
                }
            }
            for (int q = 0; q < len; ++q) {
                auto [t, i, j, fixed] = options[q];
                if (!fixed) layer[t].banned[i] ^= bit(j);
            }
            return;
        }
        require(!proof);
        ++leaves;
        if (core) {
            for (int t = 0; t < d; ++t) std::cout << code(t);
            std::cout << '\n';
        } else match(0, all & ~layer[0].used, "");
    }
};
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "nine") {
        std::string prefix;
        int num = 0;
        while (std::cin >> prefix) {
            Census c(9, 5, -1, false, false);
            c.project(prefix);
            std::cout << "opening " << prefix << '\n';
            c.walk(0);
            std::cout << "end " << c.leaves << '\n';
            ++num;
        }
        require(num > 0 && std::cout.good());
        return 0;
    }
    require(argc == 5);
    std::string mode = argv[1];
    require(mode == "list" || mode == "count" || mode == "refute");
    int n = std::stoi(argv[2]), d = std::stoi(argv[3]), opening = std::stoi(argv[4]);
    require(n >= 2 && n <= max_n && d >= 1 && d <= max_d);
    if (mode == "refute") require(opening == n/2);
    Census search(n, d, opening, mode == "list", mode == "refute");
    search.walk(0);
    require(std::cout.good());
    if (mode == "count")
        std::cout << search.leaves << ' ' << search.count << ' '
                  << search.nodes << ' ' << search.dead << '\n';
}
