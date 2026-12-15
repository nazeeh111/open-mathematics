// Count failures of an ordered suffix for every placement that contains
// the sorted chain. A placement may be fictitious: we only claim a lower
// bound here. multiplicities.py supplies an independently evaluated witness.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using List = std::vector<int>;
using Row = std::vector<std::pair<int, int>>;
using Histogram = std::map<int, int>;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid multiplicity data");
}

Row read(int n) {
    int size = -1, used = 0;
    std::cin >> size;
    require(0 <= size && size <= n/2);
    Row row;
    for (int k = 0; k < size; ++k) {
        int i, j;
        std::cin >> i >> j;
        require(std::cin && 0 <= i && i < j && j < n);
        int z = (1 << i) | (1 << j);
        require(!(used & z));
        used |= z;
        row.emplace_back(i, j);
    }
    return row;
}

int evaluate(int x, const Row& row, int omit = 0, int swap = 0) {
    for (auto [i, j] : row) {
        int a = x >> i & 1, b = x >> j & 1;
        if ((omit & 1) ? ((swap & 1) && a != b) : a > b)
            x ^= (1 << i) | (1 << j);
        omit >>= 1;
        swap >>= 1;
    }
    return x;
}

int place(int x, const List& where) {
    int word = 0;
    for (; x; x &= x-1) word |= 1 << where[__builtin_ctz(x)];
    return word;
}

struct Class {
    List words;
    std::vector<List> distributions;

    void add(const Histogram& counts) {
        List support, values;
        for (auto [x, v] : counts) {
            support.push_back(x);
            values.push_back(v);
        }
        if (words.empty()) words = support;
        require(words == support);
        if (std::find(distributions.begin(), distributions.end(), values) == distributions.end())
            distributions.push_back(values);
    }
};

struct Test {
    int bits, complement, cost, index;
};

struct Arc {
    int next, coordinate;
    std::vector<Test> tests;
};

class Paths {
    int n, limit;
    const List& bad;
    const Class& type;
    List where, failed;
    std::vector<std::vector<Arc>> edges;
    int best, orientation = 0;
    const Histogram& reference;
    int threshold;
    std::uint64_t leaves = 0, minimum_count = 0;

    void visit(int v, int depth, int lower) {
        if (depth == n) {
            ++leaves;
            int local = limit+1;
            for (const List& row : type.distributions) {
                int total = 0;
                for (int j : failed) total += row[j];
                local = std::min(local, total);
                if (total <= threshold) {
                    Histogram placed;
                    for (int k = 0; k < int(row.size()); ++k)
                        placed[place(type.words[k] ^ orientation, where)] = row[k];
                    require(placed == reference);
                }
            }
            if (local < best) {
                best = local;
                minimum_count = 0;
            }
            if (local == best && best <= limit) ++minimum_count;
            return;
        }
        for (const Arc& e : edges[v]) {
            where[e.coordinate] = n-1-depth;
            int cost = lower;
            auto saved = failed.size();
            for (const Test& test : e.tests) {
                if (bad[place(test.bits, where) ^ test.complement]) {
                    cost += test.cost;
                    if (cost > limit) break;
                    failed.push_back(test.index);
                }
            }
            if (cost <= limit) visit(e.next, depth+1, cost);
            failed.resize(saved);
        }
    }

public:
    Paths(int n, int limit, const List& bad, const Class& type,
          const Histogram& reference, int threshold)
        : n(n), limit(limit), bad(bad), type(type), where(n),
          edges(type.words.size()), best(limit+1), reference(reference), threshold(threshold) {}

    void solve(int label, int flip) {
        const int all = (1 << n)-1;
        orientation = flip ? all : 0;
        const int size = int(type.words.size());
        List id(all+1, -1), least(size, all+1), words = type.words;
        for (int k = 0; k < size; ++k) {
            if (flip) words[k] ^= all;
            id[words[k]] = k;
            for (const auto& d : type.distributions) least[k] = std::min(least[k], d[k]);
        }
        require(id[0] >= 0 && id[all] >= 0 && !bad[0] && !bad[all]);
        for (int k = 0; k < size; ++k) {
            // A sorted-chain step ends at x and adds one coordinate i.
            int x = words[k];
            for (int r = x; r; r &= r-1) {
                int i = __builtin_ctz(r);
                int previous = id[x ^ (1 << i)];
                if (previous < 0) continue;
                Arc e{k, i, {}};
                for (int j = 0; j < size; ++j) {
                    int mask = 2*__builtin_popcount(words[j]) > n ? all : 0;
                    int z = words[j] ^ mask;
                    // Exactly the step that completes the shorter support.
                    if ((z & x) == z && (z >> i & 1))
                        e.tests.push_back({z, mask, least[j], j});
                }
                std::sort(e.tests.begin(), e.tests.end(),
                          [](Test a, Test b) { return a.cost > b.cost; });
                edges[previous].push_back(std::move(e));
            }
        }
        visit(id[0], 0, 0);
        std::cout << label << ' ' << flip << ' ' << size << ' '
                  << type.distributions.size() << ' ' << leaves << ' '
                  << best << ' ' << minimum_count << std::endl;
    }
};
} // namespace

int main() {
    int n, limit, depth, groups;
    std::cin >> n >> limit >> depth >> groups;
    require(std::cin && 2 <= n && n <= 18 && 0 <= limit && limit <= (1 << n)
            && depth >= 0 && groups > 0);
    std::vector<Row> tail;
    for (int i = 0; i < depth; ++i) tail.push_back(read(n));
    int all = (1 << n)-1;
    List bad(all+1);
    for (int x = 0; x <= all; ++x) {
        int y = x;
        for (const Row& row : tail) y = evaluate(y, row);
        bad[x] = bool(y & ~(y >> 1) & (all >> 1));
    }
    std::map<int, Class> classes;
    for (int group = 0; group < groups; ++group) {
        int count, a, b, c;
        std::cin >> count;
        Row first = read(n), second = read(n);
        std::cin >> a >> b >> c;
        require(std::cin && count > 0 && 0 <= a && a < (1 << first.size()) &&
                0 <= b && b < (1 << second.size()) && (c & b) == c);
        Histogram two;
        for (int x = 0; x <= all; ++x)
            ++two[evaluate(evaluate(x, first, a), second, b, c)];
        for (int k = 0; k < count; ++k) {
            int label, flip;
            std::cin >> label >> flip;
            List p(n);
            int seen = 0;
            for (int& dest : p) {
                std::cin >> dest;
                require(std::cin && 0 <= dest && dest < n);
                seen |= 1 << dest;
            }
            require(seen == all && (flip == 0 || flip == 1));
            Row third = read(n);
            Histogram counts;
            for (auto [x, multiplicity] : two)
                counts[place(evaluate(x, third), p) ^ (all*flip)] += multiplicity;
            classes[label].add(counts);
        }
    }
    // Compare every vector meeting the threshold, even ties at a placement.
    int threshold = -2, layers = -1;
    std::cin >> threshold >> layers;
    require(std::cin && -1 <= threshold && threshold <= limit && 0 <= layers && layers <= 3);
    Histogram reference;
    if (layers) {
        std::vector<Row> example;
        for (int i = 0; i < layers; ++i) example.push_back(read(n));
        for (int x = 0; x <= all; ++x) {
            int y = x;
            for (const Row& r : example) y = evaluate(y, r);
            ++reference[y];
        }
    }
    std::cin >> std::ws;
    require(std::cin.eof());
    for (const auto& [label, type] : classes)
        for (int flip : {0, 1}) Paths(n, limit, bad, type, reference, threshold).solve(label, flip);
}
