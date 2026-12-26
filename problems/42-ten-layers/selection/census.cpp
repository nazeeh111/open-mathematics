// Exhaust the relaxation for a single six-layer signal.
// Read one instance per line: name, width, target cost, opening.
// With --control, ask only for existence in the relaxation.
// In production, print every surviving unordered pair of masks.
// A surviving product is an explicit failure of the second reduction.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::size_t;
using Word = std::uint64_t;
// Either test level can have 263 distinct words on fifteen wires.
// Keep the runtime capacity check in Levels for every instance.
using Mask = std::array<Word, 5>;
using Pair = std::pair<Mask, Mask>;
using Columns = std::vector<Pair>;

void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

int size(const Mask& s) {
    int k = 0;
    for (Word x : s) k += __builtin_popcountll(x);
    return k;
}

Mask meet(Mask a, const Mask& b) {
    for (size_t k = 0; k < a.size(); ++k) a[k] &= b[k];
    return a;
}

Mask join(Mask a, const Mask& b) {
    for (size_t k = 0; k < a.size(); ++k) a[k] |= b[k];
    return a;
}

bool disjoint(const Mask& a, const Mask& b) {
    for (size_t k = 0; k < a.size(); ++k)
        if (a[k] & b[k]) return false;
    return true;
}

template<typename T> void unique_sorted(std::vector<T>& v) {
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
}

// The smaller output is AND.  A column is (zeroes among high words,
// ones among low words). Unused high bits have value zero throughout.
struct Levels {
    std::vector<unsigned> high, low;
    int n;

    Levels(int width, int cost, const std::string& key) : n(width) {
        require(2 <= n && n <= 16 && key.size() == 2 * size_t(n), "width");
        require(cost >= 1 && 2*cost <= n+1, "levels");
        auto first = key.substr(0, n), second = key.substr(n);
        for (const auto& row : {first, second}) {
            for (int i = 0; i < n; ++i) {
                int j = row[i] - 'A';
                require(0 <= j && j < n && row[j] == 'A'+i, "matching");
            }
        }
        // Start at the exact image of row one.  Row two is disjoint.
        for (unsigned x = 0; x < (1u << n); ++x) {
            int w = __builtin_popcount(x);
            if (w != cost-1 && w != n+1-cost) continue;
            unsigned y = x;
            bool valid = true;
            for (int i = 0; i < n; ++i) {
                if (!((x >> i) & 1u)) continue;
                int a = first[i] - 'A', b = second[i] - 'A';
                if (a > i && !((x >> a) & 1u)) {
                    valid = false;
                    break;
                }
                if (b > i && !((x >> b) & 1u)) y ^= (1u<<i) | (1u<<b);
            }
            if (valid) (w == cost-1 ? low : high).push_back(y);
        }
        for (auto v : {&low, &high}) {
            unique_sorted(*v);
            require(!v->empty() && v->size() <= 64 * Mask{}.size(), "mask capacity");
        }
    }

    Columns columns() const {
        Columns out(n);
        for (int i = 0; i < n; ++i) {
            auto& [a,b] = out[i];
            for (size_t j = 0; j < high.size(); ++j)
                if (!((high[j] >> i) & 1u)) a[j/64] |= Word(1) << (j%64);
            for (size_t j = 0; j < low.size(); ++j)
                if ((low[j] >> i) & 1u) b[j/64] |= Word(1) << (j%64);
        }
        return out;
    }
};

// Include all idles and allow arbitrary reuse of a subexpression.
Columns next(const Columns& in) {
    Columns out = in;
    for (size_t i = 0; i < in.size(); ++i) {
        const auto& [a,b] = in[i];
        for (size_t j = 0; j < i; ++j) {
            const auto& [c,d] = in[j];
            out.emplace_back(join(a,c), meet(b,d));
            out.emplace_back(meet(a,c), join(b,d));
        }
    }
    unique_sorted(out);
    return out;
}

// Each node represents an interval of a sorted array and stores
// the intersection of all its members. A query hitting that
// intersection cannot be disjoint from any member of the interval.
class Index {
    struct Node {
        Mask common;
        int left, right;
    };
    std::vector<Node> nodes;
    int build(int begin, int end) {
        int here = int(nodes.size());
        nodes.emplace_back();
        if (end - begin <= 12) {
            Mask all = entries[begin];
            for (int k = begin+1; k < end; ++k) all = meet(all, entries[k]);
            nodes[here] = {all, begin, end};
        } else {
            int mid = begin + (end-begin)/2;
            int l = build(begin, mid), r = build(mid, end);
            // Child indices are positive. The minus sign distinguishes a branch.
            nodes[here] = {meet(nodes[l].common, nodes[r].common), -l, r};
        }
        return here;
    }

    bool visit(int i, const Mask& test, std::set<Pair>* hits) const {
        const Node& q = nodes[i];
        if (!disjoint(q.common, test)) return false;
        if (q.left < 0) {
            bool found = visit(-q.left, test, hits);
            if (!hits && found) return true;
            return visit(q.right, test, hits) || found;
        }
        bool found = false;
        for (int k = q.left; k < q.right; ++k) {
            if (!disjoint(entries[k], test)) continue;
            if (!hits) return true;
            hits->insert(std::minmax(entries[k], test));
            found = true;
        }
        return found;
    }

public:
    std::vector<Mask> entries;
    void prepare() {
        unique_sorted(entries);
        require(entries.size() < std::numeric_limits<int>::max()/2u, "index capacity");
        nodes.reserve(entries.size()/3+1);
        if (!entries.empty()) build(0, int(entries.size()));
    }
    bool find(const Mask& test, std::set<Pair>* hits = nullptr) const {
        return !entries.empty() && visit(0, test, hits);
    }
};

struct Unready {
    Mask a, b;
    int missing, extra;
};

struct Search {
    int high, low;
    size_t fourth;
    std::vector<Mask> ready;
    std::vector<Unready> rest;
    Index small;
    std::set<Pair> hits;

    explicit Search(const Levels& w) : high(int(w.high.size())), low(int(w.low.size())) {
        auto terms = next(next(w.columns()));
        fourth = terms.size();
        std::vector<Mask> raw;
        for (const auto& [a,b] : terms) {
            if (a == Mask{}) raw.push_back(b);
            else rest.push_back({a,b,size(a),size(b)});
        }
        // Every deleted ready mask contains a retained one.
        std::sort(raw.begin(), raw.end(), [](const Mask& a, const Mask& b) {
            return size(a) < size(b);
        });
        for (const auto& b : raw) {
            bool keep = true;
            for (const auto& x : ready)
                if (meet(x,b) == x) { keep = false; break; }
            if (keep) ready.push_back(b);
        }
        std::sort(rest.begin(), rest.end(), [](const Unready& a, const Unready& b) {
            return a.missing < b.missing;
        });
    }

    template<class F> void products(F visit) const {
        for (size_t i = 0; i < ready.size(); ++i)
            for (size_t j = 0; j <= i; ++j)
                visit(meet(ready[i], ready[j]));
    }

    // At least one member of a disjoint pair has size at most low/2.
    // A small union has two small operands.
    void prepare() {
        auto save = [&](Mask x) {
            if (2*size(x) <= low) small.entries.push_back(x);
        };
        products(save);
        std::vector<Unready> short_list;
        for (const auto& a : rest)
            if (2*a.extra <= low) short_list.push_back(a);
        for (size_t i = 0; i < short_list.size(); ++i) {
            const auto& x = short_list[i];
            if (2*x.missing > high) break;
            for (size_t j = i+1; j < short_list.size(); ++j) {
                const auto& y = short_list[j];
                if (x.missing + y.missing > high) break;
                if (disjoint(x.a,y.a)) save(join(x.b,y.b));
            }
        }
        small.prepare();
    }

    bool run(bool control) {
        prepare();
        if (small.entries.empty()) return false;
        // Probe every product and every union, including the small ones.
        // A union can be skipped if its first operand hits every small mask.
        auto keep = control ? nullptr : &hits;
        for (size_t i = 0; i < ready.size(); ++i) {
            for (size_t j = 0; j <= i; ++j) {
                if (small.find(meet(ready[i],ready[j]), keep) && control) return true;
            }
        }
        for (size_t i = 0; i < rest.size(); ++i) {
            const auto& u = rest[i];
            if (2*u.missing > high) break;
            if (!small.find(u.b)) continue;
            for (size_t j = i+1; j < rest.size(); ++j) {
                const auto& v = rest[j];
                if (u.missing + v.missing > high) break;
                if (disjoint(u.a,v.a) && small.find(join(u.b,v.b), keep) && control)
                    return true;
            }
        }
        // This includes products found only as a small partner of a larger union.
        if (!hits.empty()) {
            std::set<Mask> parts;
            for (const auto& [a,b] : hits) {
                parts.insert(a);
                parts.insert(b);
            }
            products([&](const Mask& x) {
                require(parts.count(x) == 0, "a product survives: reconstruction must change");
            });
        }
        return !hits.empty();
    }

    void write(const std::string& id) const {
        std::cout << "row " << id << ' ' << high << ' ' << low << ' ' << fourth
                  << ' ' << ready.size() << ' ' << small.entries.size() << ' ' << hits.size() << '\n';
        for (const auto& [a,b] : hits) {
            std::cout << "pair";
            for (const auto& x : {a,b}) {
                std::cout << ' ';
                for (int i = low-1; i >= 0; --i)
                    std::cout << ((x[i/64] >> (i%64)) & 1);
            }
            std::cout << '\n';
        }
        std::cout.flush();
        require(bool(std::cout), "output");
    }
};
}

int main(int argc, char** argv) {
    bool control = argc == 2 && std::string(argv[1]) == "--control";
    bool levels = argc == 2 && std::string(argv[1]) == "--levels";
    require(argc == 1 || control || levels, "arguments");
    std::string id, key;
    int n, cost;
    size_t count = 0;
    while (std::cin >> id) {
        require(bool(std::cin >> n >> cost >> key), "input");
        require(control || (13 <= n && n <= 15 && cost == 6), "instance");
        const Levels words(n,cost,key);
        ++count;
        if (levels) {
            std::cout << id << ' ' << words.high.size() << ' ' << words.low.size() << '\n';
            continue;
        }
        Search task(words);
        bool found = task.run(control);
        if (control) std::cout << id << ' ' << found << std::endl;
        else task.write(id);
    }
    require(count && std::cin.eof(), "input ended unexpectedly");
}
