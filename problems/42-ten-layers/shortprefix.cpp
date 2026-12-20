// A cover of small prefix images. Every elimination has a checked witness.
// Usage: executable width layers first_matching_size second_matching_limit
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int width = 10;
using U = std::uint64_t;
using Row = std::vector<std::pair<int, int>>;
using List = std::vector<int>;
using Index = std::array<int, width>;

int n, mask;
int first(int v) { return __builtin_ctz(v); }  // v is nonzero at each call
int size(int v) { return __builtin_popcount(v); }
void require(bool ok) {
    if (!ok) throw std::runtime_error("prefix cover check failed");
}

// At most 252 words of one nonconstant weight, in nine-bit lanes.
using Counts = __uint128_t;
bool fits(Counts a, Counts b) {
    constexpr Counts high = (((Counts(1) << 81) - 1) / 511) << 8;
    return (((high | b) - a) & high) == high;
}

struct Bits {
    std::array<U, 16> data{};

    void add(int x) { data[x / 64] |= U(1) << (x % 64); }
    bool has(int x) const { return data[x / 64] >> (x % 64) & 1; }
    int count() const {
        int result = 0;
        for (auto v : data) result += __builtin_popcountll(v);
        return result;
    }
    List words() const {
        List result;
        for (unsigned i = 0; i < data.size(); ++i)
            for (U v = data[i]; v; v &= v-1)
                result.push_back(64*i + __builtin_ctzll(v));
        return result;
    }
};

struct Image {
    Bits bits;
    List words;
    Counts total = 0;
    std::array<Counts, width> ones{};
    Index above{};  // j in above[i] means x_i <= x_j on all words

    explicit Image(const Bits& s) : bits(s), words(s.words()) {
        above.fill(mask);
        for (int x : words) if (x != 0 && x != mask) {
            Counts unit = Counts(1) << (9*(size(x)-1));
            total += unit;
            for (int u = x; u; u &= u-1) {
                int i = first(u);
                ones[i] += unit;
                above[i] &= x;
            }
        }
        for (int i = 0; i <= n; ++i) require(bits.has((1 << n)-(1 << i)));
    }
};

Bits reflect(const Image& a) {
    Bits b;
    for (int x : a.words) {
        int y = 0;
        for (int j = 0; j < n; ++j) if (!(x >> j & 1)) y |= 1 << (n-1-j);
        b.add(y);
    }
    return b;
}

struct Inclusion {
    const Image &a, &b;
    Index dest{};

    bool search(int left, const Index& allowed) {
        if (!left) {
            int seen = 0;
            for (int i = 0; i < n; ++i) seen |= 1 << dest[i];
            require(seen == mask);
            for (int x : a.words) {
                int y = 0;
                for (int u = x; u; u &= u-1) y |= 1 << dest[first(u)];
                if (!b.bits.has(y)) return false;
            }
            return true;
        }
        int i = first(left);
        for (int p = left; p; p &= p-1)
            if (size(allowed[first(p)]) < size(allowed[i])) i = first(p);
        left ^= 1 << i;
        for (int p = allowed[i]; p; p &= p-1) {
            int j = first(p);
            dest[i] = j;
            Index next = allowed;
            bool feasible = true;
            for (int r = left; r; r &= r-1) {
                int h = first(r);
                int options = allowed[h] & ~(1 << j);
                // Inequalities on the target must hold on the source.
                if (!(a.above[i] >> h & 1)) options &= ~b.above[j];
                if (!(a.above[h] >> i & 1))
                    for (int u = options; u; u &= u-1) {
                        int t = first(u);
                        if (b.above[t] >> j & 1) options ^= 1 << t;
                    }
                if (!options) { feasible = false; break; }
                next[h] = options;
            }
            if (feasible && search(left, next)) return true;
        }
        return false;
    }

    bool found() {
        if (!fits(a.total, b.total)) return false;
        Index allowed{};
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j)
                if (fits(a.ones[i], b.ones[j]) &&
                    fits(a.total-a.ones[i], b.total-b.ones[j]) &&
                    size(b.above[j]) <= size(a.above[i])) allowed[i] |= 1 << j;
            if (!allowed[i]) return false;
        }
        return search(mask, allowed);
    }
};

void generate(int free, Row& r, std::vector<Row>& rows) {
    if (!free) { rows.push_back(r); return; }
    int i = first(free);
    free ^= 1 << i;
    generate(free, r, rows);
    for (int a = free; a; a &= a-1) {
        int j = first(a);
        r.emplace_back(i, j);
        generate(free ^ (1 << j), r, rows);
        r.pop_back();
    }
}

int evaluate(int x, const Row& row) {
    for (auto [i, j] : row)
        if ((x >> i & 1) && !(x >> j & 1)) x ^= (1 << i) | (1 << j);
    return x;
}

struct Candidate {
    Bits bits;
    int count;
    bool operator<(const Candidate& b) const {
        return count == b.count ? bits.data < b.bits.data : count < b.count;
    }
};

void build(int layers, int pairs, int second) {
    require(3 <= n && n <= width && 1 <= layers && 0 <= pairs && 2*pairs <= n);
    require(0 <= second && 2*second <= n);
    mask = (1 << n)-1;
    Row empty, initial;
    std::vector<Row> rows;
    generate(mask, empty, rows);
    std::vector<std::array<std::uint16_t, 1 << width>> table(rows.size());
    for (unsigned j = 0; j < rows.size(); ++j)
        for (int x = 0; x <= mask; ++x) table[j][x] = evaluate(x, rows[j]);
    for (int i = 0; i < 2*pairs; i += 2) initial.emplace_back(i, i+1);
    Bits start;
    for (int x = 0; x <= mask; ++x) start.add(evaluate(x, initial));
    std::vector<Image> family;
    family.emplace_back(start);

    for (int layer = 2; layer <= layers; ++layer) {
        std::vector<Candidate> next;
        for (const Image& parent : family) {
            // Verify the shortcut for inactive edges independently.
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
                if (!(parent.above[i] >> j & 1)) continue;
                for (int x : parent.words) require((x >> i & 1) <= (x >> j & 1));
            }
            for (unsigned j = 0; j < rows.size(); ++j) {
                if (layer == 2 && int(rows[j].size()) > second) continue;
                bool inert = false;
                for (auto [u, v] : rows[j]) if (parent.above[u] >> v & 1) {
                    inert = true;
                    break;
                }
                if (inert) continue;  // same image with that gate omitted
                Bits z;
                for (int x : parent.words) z.add(table[j][x]);
                next.push_back({z, z.count()});
            }
        }
        std::sort(next.begin(), next.end());
        auto stop = std::unique(next.begin(), next.end(), [](const Candidate& a,
                                                            const Candidate& b) {
            return a.bits.data == b.bits.data;
        });
        std::vector<Image> keep, dual;
        for (auto p = next.begin(); p != stop; ++p) {
            Image current(p->bits);
            bool covered = false;
            for (unsigned i = 0; i < keep.size(); ++i)
                if (Inclusion{keep[i], current}.found() || Inclusion{dual[i], current}.found()) {
                    covered = true;
                    break;
                }
            if (!covered) {
                keep.push_back(current);
                dual.emplace_back(reflect(current));
            }
        }
        require(!keep.empty());
        std::cout << "layer " << layer << ' ' << next.size() << ' ' << stop-next.begin()
                  << ' ' << keep.size() << '\n';
        family.swap(keep);
        std::cout.flush();
    }
    for (const auto& image : family) {
        std::cout << "set";
        for (int x : image.words) std::cout << ' ' << x;
        std::cout << '\n';
    }
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    n = std::stoi(argv[1]);
    build(std::stoi(argv[2]), std::stoi(argv[3]), std::stoi(argv[4]));
}
