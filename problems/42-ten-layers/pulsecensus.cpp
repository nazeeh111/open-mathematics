// One-token necessary condition for a sorter on 2m inputs.
// Enumerate every m-wire sorter of the indicated depth, including repetitions
// and idle layers. Only the search for a *partner* uses equivalence classes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Count = std::uint64_t;
constexpr int limit = 6;
using Signals = std::array<Mask, limit>;

void require(bool ok) {
    if (!ok) throw std::runtime_error("inconsistent pulse census");
}

Mask bit(int x) { return Mask{1} << x; }
int pop(Mask x) { return __builtin_popcountll(x); }
int first(Mask x) { return __builtin_ctzll(x); }  // callers require x != 0

struct Row {
    struct Edge { int a, b, offset; Mask swap; };
    std::vector<Edge> gates;
    int idle;
    Mask image(Mask x) const {
        for (auto e : gates)
            x = (x & ~e.swap) | ((x & e.swap) << e.offset);
        return x;
    }
    Mask inverse(Mask x) const {
        for (auto e : gates)
            x = (x & ~e.swap) | ((x >> e.offset) & e.swap);
        return x;
    }
};

struct Record {
    Count count = 0;
    std::vector<std::pair<int, Mask>> options;
};

struct Slot {
    Mask hit, bad;
};

// For one input store the idle times of its pulse and the family of
// available-time masks on which an opposite pulse can be accommodated.
using Profile = std::array<std::pair<int, Mask>, limit>;

bool match(const int* graph, int m, int i = 0, int used = 0) {
    if (i == m) return true;
    for (int x = graph[i] & ~used; x; x &= x - 1)
        if (match(graph, m, i + 1, used | (x & -x))) return true;
    return false;
}

struct Census {
    int m, d, minimum_idle;
    Mask cube = 0, chain = 0;
    Signals inputs{}, target{};
    std::vector<Row> rows;
    std::array<Mask, 1 << limit> supersets{};
    std::array<std::vector<Mask>, 3> covers;
    std::unordered_map<Mask, Record> memo[limit + 1];
    std::array<int, limit> path{};
    std::array<Slot, limit> choices[limit];
    int options[limit];
    Mask possible[limit + 1]{};
    Count seen = 0, retained = 0;
    std::set<Profile> profiles;

    explicit Census(int width, int length) : m(width), d(length) {
        require(2 <= m && m <= limit && 1 <= d && d <= limit);
        int h = 0;
        while ((1 << h) < m - 1) ++h;
        minimum_idle = 1 + (d < 2 * h + 1);
        for (int x = 0; x < (1 << m); ++x) {
            cube |= bit(x);
            chain |= bit((1 << m) - (1 << (m - pop(x))));
            for (int i = 0; i < m; ++i) {
                if ((x >> i) & 1) inputs[i] |= bit(x);
                if (i >= m - pop(x)) target[i] |= bit(x);
            }
        }
        for (int a = 0; a < (1 << d); ++a)
            for (int b = 0; b < (1 << d); ++b)
                if ((a & b) == a) supersets[a] |= bit(b);

        generate((1 << m) - 1, Row{{}, (1 << m) - 1});
        const int counts[] = {1, 1, 2, 4, 10, 26, 76};
        require(int(rows.size()) == counts[m]);
        covers[0] = {chain};
        for (int h = 1; h <= 2; ++h) {
            // A prefix image can be completed only if it lies in one
            // such preimage. Monotonicity of preimages permits keeping
            // only maximal sets. The recursion still tries all the rows.
            std::set<Mask> sets;
            for (const auto& r : rows)
                for (auto y : covers[h - 1]) sets.insert(r.inverse(y));
            for (Mask x : sets) {
                auto larger = [x](Mask y) { return x != y && !(x & ~y); };
                if (std::none_of(sets.begin(), sets.end(), larger))
                    covers[h].push_back(x);
            }
        }
    }

    void generate(int free, const Row& r) {
        if (!free) {
            rows.push_back(r);
            return;
        }
        int a = first(free);
        free ^= 1 << a;
        generate(free, r);
        for (int x = free; x; x &= x - 1) {
            int b = first(x);
            Row next = r;
            next.gates.push_back({a, b, (1 << b) - (1 << a), inputs[a] & ~inputs[b]});
            next.idle ^= (1 << a) | (1 << b);
            generate(free ^ (1 << b), next);
        }
    }

    Count count(int h, Mask x) {
        if (!h) return x == chain;
        auto [pos, fresh] = memo[h].try_emplace(x);
        Record& rec = pos->second;
        if (!fresh) return rec.count;
        if (h <= 2) {
            auto contains = [x](Mask y) { return !(x & ~y); };
            if (std::none_of(covers[h].begin(), covers[h].end(), contains)) return 0;
        }
        for (int k = 0; k < int(rows.size()); ++k) {
            Mask y = rows[k].image(x);
            Count ways = count(h - 1, y);
            if (ways) {
                rec.options.emplace_back(k, y);
                rec.count += ways;
            }
        }
        return rec.count;
    }

    Mask serve(int t, Mask remaining, int used) const {
        if (!remaining) return supersets[used];
        if (remaining & ~possible[t]) return 0;
        require(t < d);
        Mask answer = serve(t + 1, remaining, used);
        for (int a = 0; a < options[t]; ++a) {
            auto s = choices[t][a];
            if (remaining & s.bad) continue;
            if (remaining & s.hit)
                answer |= serve(t + 1, remaining & ~s.hit, used | (1 << t));
        }
        return answer;
    }

    void inspect() {
        ++seen;
        Profile profile{};
        for (int i = 0; i < m; ++i) {
            int pulse = i, times = 0;
            for (int t = 0; t < d; ++t) {
                const Row& r = rows[path[t]];
                if ((r.idle >> pulse) & 1) times |= 1 << t;
                for (auto e : r.gates)
                    if (pulse == e.a) pulse = e.b;
            }
            require(pulse == m - 1);
            if (pop(times) < minimum_idle) return;
            profile[i].first = times;
        }

        Signals values[limit + 1], useful{};
        values[0] = inputs;
        for (int t = 0; t < d; ++t) {
            auto& out = values[t + 1];
            out = values[t];
            for (auto e : rows[path[t]].gates) {
                out[e.a] &= values[t][e.b];
                out[e.b] |= values[t][e.a];
            }
        }
        require(values[d] == target);
        for (int i = 0; i < m; ++i)
            useful[i] = target[i] & ~(i ? target[i - 1] : 0);
        for (int t = d - 1; t >= 0; --t) {
            const Row& r = rows[path[t]];
            possible[t] = possible[t + 1];
            options[t] = 0;
            for (int free = r.idle; free; free &= free - 1) {
                int i = first(free);
                if (!useful[i]) continue;
                choices[t][options[t]++] = {values[t][i], values[t][i] & ~useful[i]};
                possible[t] |= useful[i];
            }
            // Removing a one from 11 changes the low output. Removing
            // a lone one changes the high output.
            for (auto e : r.gates) {
                Mask v = useful[e.a] | (useful[e.b] & ~values[t + 1][e.a]);
                useful[e.a] = v & values[t][e.a];
                useful[e.b] = v & values[t][e.b];
            }
        }
        for (int i = 0; i < m; ++i) {
            Mask a = serve(0, (cube ^ 1) & ~inputs[i], 0);
            if (!a) return;
            profile[i].second = a;
        }
        ++retained;
        std::sort(profile.begin(), profile.begin() + m);
        profiles.insert(profile);
    }

    void enumerate(int h, Mask x) {
        if (!h) {
            inspect();
            return;
        }
        for (auto [k, y] : memo[h].at(x).options) {
            path[d - h] = k;
            enumerate(h - 1, y);
        }
    }

    bool compatible(const Profile& a, const Profile& b) const {
        int graph[limit]{};
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < m; ++j)
                if ((a[i].second & bit(b[j].first)) && (b[j].second & bit(a[i].first)))
                    graph[i] |= 1 << j;
            if (!graph[i]) return false;
        }
        return match(graph, m);
    }

    void run() {
        Count sides = count(d, cube);
        enumerate(d, cube);
        require(sides == seen);
        Count hits = 0;
        for (auto a = profiles.begin(); a != profiles.end(); ++a)
            for (auto b = profiles.begin(); b != std::next(a); ++b)
                hits += compatible(*a, *b);
        std::cout << m << ' ' << d << ' ' << seen << ' ' << retained
                  << ' ' << profiles.size() << ' ' << hits << std::endl;
    }
};
}

int main() {
    for (int m = 3; m <= 6; ++m) {
        if (m <= 4) Census(m, m + 1).run();
        Census(m, m).run();
    }
}
