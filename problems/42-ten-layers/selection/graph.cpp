// Alternative enumeration for the two test levels in the rank paper.
// The graph has one vertex per unready fourth-layer column. Its edges
// represent ready OR outputs, with no restriction on their support size.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {
using namespace std;
using Word = uint64_t;

void require(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

struct Mask {
    array<Word, 5> bits{};

    void add(int i) {
        require(i >= 0 && i < 320, "test level too large");
        bits[i/64] |= Word(1) << (i%64);
    }
    bool has(int i) const { return (bits[i/64] >> (i%64)) & 1; }
    int count() const {
        int n = 0;
        for (Word x : bits) n += __builtin_popcountll(x);
        return n;
    }
    bool meets(const Mask& b) const {
        for (int i = 0; i < 5; ++i) if (bits[i] & b.bits[i]) return true;
        return false;
    }
    Mask operator&(const Mask& b) const {
        Mask c;
        for (int i = 0; i < 5; ++i) c.bits[i] = bits[i] & b.bits[i];
        return c;
    }
    Mask operator|(const Mask& b) const {
        Mask c;
        for (int i = 0; i < 5; ++i) c.bits[i] = bits[i] | b.bits[i];
        return c;
    }
    bool operator==(const Mask& b) const { return bits == b.bits; }
    bool operator<(const Mask& b) const { return bits < b.bits; }
    void print(int width) const {
        for (int i = width-1; i >= 0; --i) cout << int(has(i));
    }
};

struct Hash {
    size_t operator()(const Mask& s) const {
        Word h = 13;
        for (Word x : s.bits) h = (h ^ x) * 0x9e3779b97f4a7c15ULL + (h >> 31);
        return size_t(h ^ (h >> 32));
    }
};

// A is the set of high tests that give zero. B is the set of low
// tests that give one. Sort first by |B| to permit a one-way sweep
// for inclusion-minimal ready masks.
struct Column {
    Mask a, b;
    int high, low;
    Column(Mask x, Mask y) : a(x), b(y), high(x.count()), low(y.count()) {}
    bool operator<(const Column& v) const {
        return tie(low, high, b, a) < tie(v.low, v.high, v.b, v.a);
    }
    bool operator==(const Column& v) const { return a == v.a && b == v.b; }
};

struct Opening {
    int high, low;
    vector<Column> columns;

    Opening(int n, int k, const string& key) {
        require(n >= 2 && n <= 15 && int(key.size()) == 2*n, "bad width");
        require(k >= 1 && 2*k <= n+1, "bad levels");
        vector<pair<int,int>> gates;
        for (int t = 0; t < 2; ++t) {
            for (int i = 0; i < n; ++i) {
                int j = key[t*n+i] - 'A';
                require(0 <= j && j < n && key[t*n+j] == 'A'+i, "bad matching");
                if (i < j) gates.emplace_back(1 << i, 1 << j);
            }
        }
        set<int> tests[2];
        for (int x = 0; x < (1 << n); ++x) {
            const int weight = __builtin_popcount(unsigned(x));
            if (weight != k-1 && weight != n+1-k) continue;
            int y = x;
            for (auto [i,j] : gates) if ((y&i) && !(y&j)) y ^= i|j;
            tests[weight == k-1].insert(y);
        }
        high = int(tests[0].size());
        low = int(tests[1].size());
        require(high <= 320 && low <= 320, "mask capacity");
        for (int i = 0; i < n; ++i) {
            Mask a, b;
            int p = 0;
            for (int w : tests[0]) {
                if (!(w & (1 << i))) a.add(p);
                ++p;
            }
            p = 0;
            for (int w : tests[1]) {
                if (w & (1 << i)) b.add(p);
                ++p;
            }
            columns.emplace_back(a,b);
        }
        for (int t = 0; t < 2; ++t) {
            vector<Column> next;
            for (size_t i = 0; i < columns.size(); ++i) {
                const auto& x = columns[i];
                next.push_back(x);
                for (size_t j = 0; j < i; ++j) {
                    const auto& y = columns[j];
                    next.emplace_back(x.a | y.a, x.b & y.b);
                    next.emplace_back(x.a & y.a, x.b | y.b);
                }
            }
            sort(next.begin(), next.end());
            next.erase(unique(next.begin(), next.end()), next.end());
            columns.swap(next);
        }
    }
};

// The leaves contain all products R & S of minimal ready masks.
// Split on any varying bit. A bit common to the entire node is
// sufficient to rule out disjointness with a query containing that bit.
struct Products {
    struct Node {
        int begin, end, left, right;
        Mask common;
    };
    vector<Mask> list;
    vector<Node> tree;

    int split(int begin, int end) {
        Mask common = list[begin], any = common;
        for (int i = begin+1; i < end; ++i) {
            common = common & list[i];
            any = any | list[i];
        }
        int root = int(tree.size());
        tree.push_back({begin, end, -1, -1, common});
        if (end-begin <= 10 || common == any) return root;
        int k = 0;
        while (common.has(k) == any.has(k)) ++k;
        auto it = partition(list.begin()+begin, list.begin()+end,
                            [k](const Mask& a) { return !a.has(k); });
        int pivot = int(it-list.begin());
        require(begin < pivot && pivot < end, "bad product split");
        int left = split(begin, pivot), right = split(pivot, end);
        tree[root].left = left;
        tree[root].right = right;
        return root;
    }
    bool disjoint(const Mask& s, int i = 0) const {
        if (tree.empty()) return false;
        const Node& v = tree[i];
        if (v.common.meets(s)) return false;
        if (v.left >= 0) return disjoint(s, v.left) || disjoint(s, v.right);
        for (int j = v.begin; j < v.end; ++j) if (!list[j].meets(s)) return true;
        return false;
    }
};

struct Graph {
    vector<Column> vertex;
    vector<Mask> ready;
    Products products;
    unordered_set<Mask,Hash> small;
    set<pair<Mask,Mask>> answers;
    vector<Word> adjacency;
    vector<int> degree;
    int stride, high, low;

    Word* row(int i) { return adjacency.data() + size_t(i)*stride; }

    explicit Graph(const Opening& o) : high(o.high), low(o.low) {
        for (const auto& x : o.columns) {
            if (x.high) vertex.push_back(x);
            else {
                bool keep = true;
                for (const Mask& y : ready) {
                    if ((x.b & y) == y) { keep = false; break; }
                }
                if (keep) ready.push_back(x.b);
            }
        }
        for (size_t i = 0; i < ready.size(); ++i) {
            for (size_t j = 0; j <= i; ++j) {
                Mask p = ready[i] & ready[j];
                products.list.push_back(p);
                if (2*p.count() <= low) small.insert(p);
            }
        }
        if (!products.list.empty()) products.split(0, int(products.list.size()));
    }

    void edges() {
        int m = int(vertex.size());
        vector<int> order;
        for (int i = 0; i < m; ++i) order.push_back(i);
        sort(order.begin(), order.end(), [&](int i, int j) {
            return vertex[i].high < vertex[j].high;
        });
        stride = (m+63)/64;
        adjacency.assign(size_t(m)*stride, 0);
        degree.assign(m, 0);
        for (int k = 0; k < m; ++k) {
            int i = order[k];
            const auto& x = vertex[i];
            if (2*x.high > high) break;
            for (int p = k+1; p < m; ++p) {
                int j = order[p];
                const auto& y = vertex[j];
                if (x.high + y.high > high) break;
                if (x.a.meets(y.a)) continue;
                row(i)[j/64] |= Word(1) << (j%64);
                row(j)[i/64] |= Word(1) << (i%64);
                ++degree[i];
                ++degree[j];
                // The small-mask count is only a consistency check.
                if (2*max(x.low, y.low) <= low) {
                    Mask s = x.b | y.b;
                    if (2*s.count() <= low) small.insert(s);
                }
            }
        }
    }

    bool run(bool control) {
        for (const Mask& p : products.list) if (products.disjoint(p)) {
            if (control) return true;
            throw runtime_error("two products survived");
        }
        edges();
        int m = int(vertex.size());
        vector<Word> marked(stride);
        vector<int> candidates;
        for (int i = 0; i < m; ++i) {
            if (!degree[i]) continue;
            const Mask& x = vertex[i].b;
            int stop = i/64+1;
            bool has_smaller = false;
            for (int r = 0; r < stop; ++r) {
                Word a = row(i)[r];
                if (r+1 == stop) a &= ~Word(0) >> (63-i%64);
                if (a) { has_smaller = true; break; }
            }
            if (!has_smaller) continue;
            // An edge mask contains x. Check for products disjoint
            // from the full mask only if some product already avoids x.
            if (products.disjoint(x)) {
                for (int w = 0; w < stop; ++w) {
                    for (Word r = row(i)[w]; r; r &= r-1) {
                        int j = 64*w + __builtin_ctzll(r);
                        if (j > i) break;
                        if (products.disjoint(x | vertex[j].b)) {
                            if (control) return true;
                            throw runtime_error("a product and an edge survived");
                        }
                    }
                }
            }
            // For two edges (i,u) and (j,k), choose i greatest among
            // all four vertices. Retain j,k <= i avoiding B_i. One of
            // their A sets must cover at most half of the high tests.
            candidates.clear();
            fill(marked.begin(), marked.begin()+stop, 0);
            for (int j = 0; j <= i; ++j) if (degree[j] && !x.meets(vertex[j].b)) {
                marked[j/64] |= Word(1) << (j%64);
                if (2*vertex[j].high <= high) candidates.push_back(j);
            }
            for (int j : candidates) for (int p = 0; p < stop; ++p) {
                for (Word z = marked[p] & row(j)[p]; z; z &= z-1) {
                    int k = 64*p + __builtin_ctzll(z);
                    if (j > k && 2*vertex[k].high <= high) continue;
                    Mask b = vertex[j].b | vertex[k].b;
                    for (int w = 0; w < stop; ++w) {
                        for (Word a = row(i)[w]; a; a &= a-1) {
                            int u = 64*w + __builtin_ctzll(a);
                            if (u > i) break;
                            if (vertex[u].b.meets(b)) continue;
                            if (control) return true;
                            Mask other = x | vertex[u].b;
                            require(!other.meets(b), "invalid disjoint pair");
                            answers.emplace(min(other,b), max(other,b));
                        }
                    }
                }
            }
        }
        return !answers.empty();
    }
};

void process(const string& name, int n, int k, const string& key, bool control) {
    Opening opening(n,k,key);
    Graph graph(opening);
    bool found = graph.run(control);
    if (control) {
        cout << name << ' ' << found << '\n';
        return;
    }
    cout << "row " << name << ' ' << opening.high << ' ' << opening.low
         << ' ' << opening.columns.size() << ' ' << graph.ready.size()
         << ' ' << graph.small.size() << ' ' << graph.answers.size() << '\n';
    for (const auto& [a,b] : graph.answers) {
        cout << "pair ";
        a.print(opening.low);
        cout << ' ';
        b.print(opening.low);
        cout << '\n';
    }
}
}

int main(int argc, char** argv) {
    bool control = argc == 2 && std::string(argv[1]) == "--control";
    require(argc == 1 || control, "arguments");
    std::string name, key;
    int n, k, count = 0;
    while (std::cin >> name) {
        require(bool(std::cin >> n >> k >> key), "incomplete input");
        require(control || (n >= 13 && n <= 15 && k == 6), "wrong instance");
        process(name,n,k,key,control);
        ++count;
    }
    require(count && std::cin.eof() && bool(std::cout.flush()), "stream error");
}
