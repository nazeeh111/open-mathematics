#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

constexpr int n = 8;
using Row = std::array<int, n>;
using Table = std::array<Row, n>;

// rank[m][w] is the man's rank. A woman prefers larger ranks in her column.
class Counter {
    const Table &rank;
    unsigned compatible[n][n][n]{};

    int extend(int man, std::array<unsigned, n> options) const {
        if (man == n) return 1;
        int count = 0;
        for (unsigned choices = options[man]; choices; choices &= choices - 1) {
            int w = __builtin_ctz(choices);
            auto next = options;
            bool feasible = true;
            for (int j = man + 1; j < n; ++j) {
                next[j] &= compatible[man][w][j];
                if (!next[j]) { feasible = false; break; }
            }
            if (feasible) count += extend(man + 1, next);
        }
        return count;
    }
public:
    explicit Counter(const Table &r) : rank(r) {
        for (int i = 0; i < n; ++i)
            for (int w = 0; w < n; ++w)
                for (int j = i + 1; j < n; ++j)
                    for (int v = 0; v < n; ++v) {
                        if (v == w) continue;
                        if (rank[i][v] < rank[i][w] && rank[i][v] > rank[j][v]) continue;
                        if (rank[j][w] < rank[j][v] && rank[j][w] > rank[i][w]) continue;
                        compatible[i][w][j] |= 1u << v;
                    }
    }

    int count() const {
        std::array<unsigned,n> options;
        options.fill((1u << n) - 1);
        return extend(0, options);
    }
};

std::set<Table> trades(const Table &rank) {
    std::set<Table> result;
    for (int i = 0; i < n; ++i)
        for (int j = i+1; j < n; ++j)
            for (int w = 0; w < n; ++w)
                for (int v = w+1; v < n; ++v) {
                    if (rank[i][w] != rank[j][v] || rank[i][v] != rank[j][w]) continue;
                    Table copy = rank;
                    std::swap(copy[i][w], copy[i][v]);
                    std::swap(copy[j][w], copy[j][v]);
                    result.insert(copy);
                }
    return result;
}

int main(int argc, char **argv) {
    const bool emitTables = argc == 2 && std::string(argv[1]) == "--tables";
    if (argc != 1 && !emitTables) return 1;
    Row identity{0,1,2,3,4,5,6,7}, order = identity;
    std::vector<Row> automorphisms;
    do {
        bool linear = true;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                linear &= order[i^j] == (order[i]^order[j]);
        if (linear) automorphisms.push_back(order);
    } while (std::next_permutation(order.begin()+1,order.end()));
    assert(automorphisms.size()==168);

    int seeds = 0;
    std::set<Table> first, second;
    std::map<int,int> baseline, radius1, radius2;
    int best = 0;
    Table witness{};
    auto score = [&](const Table &r, std::map<int,int> &histogram) {
        if (emitTables) {
            for (const Row &row : r) for (int rank : row) std::cout << rank;
            std::cout << '\n';
            return 0;
        }
        int value = Counter(r).count();
        ++histogram[value];
        if (value > best) { best = value; witness = r; }
        return value;
    };
    do {
        bool canonical = true;
        for (const Row &a : automorphisms) {
            Row moved;
            for (int c = 0; c < n; ++c) moved[c] = a[order[c]];
            if (moved < order) { canonical = false; break; }
        }
        if (!canonical) continue;
        ++seeds;
        Table r;
        for (int i = 0; i < n; ++i)
            for (int c = 0; c < n; ++c) r[i][i^order[c]] = c;
        score(r,baseline);
        auto adjacent = trades(r);
        first.insert(adjacent.begin(),adjacent.end());
    } while (std::next_permutation(order.begin()+1,order.end()));
    assert(seeds==30);
    for (const Table &r : first) score(r,radius1);
    for (const Table &r : first) {
        auto adjacent = trades(r);
        second.insert(adjacent.begin(), adjacent.end());
    }
    for (const Table &r : second) score(r,radius2);
    if (emitTables) return 0;
    auto report = [](const char *name,const std::map<int,int> &histogram) {
        int total = 0;
        for (auto [value,freq] : histogram) total += freq;
        std::cout << name << " tables " << total << " max " << histogram.rbegin()->first
                  << " attaining " << histogram.rbegin()->second << "\n";
    };
    report("seeds",baseline); report("one_trade",radius1); report("two_trades",radius2);
    std::cout << "best_rank_matrix\n";
    for (const Row &r : witness) {
        for (size_t i = 0; i < r.size(); ++i) std::cout << (i ? " " : "") << int(r[i]);
        std::cout << '\n';
    }
}
