// Check prescribed subimages for every active fourth matching.
// The input gives the width, lists of alternatives, then third-layer images.
// Bit i corresponds to wire i+1. The smaller bit goes to the lower wire.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int max_n = 10, capacity = 1 << max_n;
using List = std::vector<int>;
using Row = std::vector<std::pair<int, int>>;
using Mask = std::uint64_t;
using Image = std::array<std::uint16_t, capacity>;
int n, full;

void require(bool ok) {
    if (!ok) throw std::runtime_error("fourth layer projection check failed");
}

int read(int low, int high) {
    int a;
    require(bool(std::cin >> a) && a >= low && a <= high);
    return a;
}

int first(int x) { return __builtin_ctz(x); }  // x is nonzero
int size(int x) { return __builtin_popcount(x); }

struct Bits {
    std::array<Mask, capacity/64> data{};
    bool has(int x) const { return data[x/64] >> (x%64) & 1; }
    void add(int x) { data[x/64] |= Mask(1) << (x%64); }
};

List read_words() {
    int count = read(n+1, full+1);
    List words;
    Bits member;
    for (int i = 0; i < count; ++i) {
        int x = read(0, full);
        require(!member.has(x));
        member.add(x);
        words.push_back(x);
    }
    for (int i = 0; i <= n; ++i) require(member.has((full >> i) << i));
    return words;
}

struct Target {
    Bits member;
    Image step{};
    int count[max_n+1]{};

    void add(int x) {
        if (member.has(x)) return;
        member.add(x);
        ++count[size(x)];
        // step[y] holds the bits b outside y such that y union {b} occurs.
        for (int v = x; v; v &= v-1) {
            int b = v & -v;
            step[x ^ b] |= b;
        }
    }
};

struct Pattern {
    List words;
    int count[max_n+1]{};
    List gaps[max_n];
    std::array<int, max_n> dest{};

    Pattern() : words(read_words()) {
        for (int x : words) {
            ++count[size(x)];
            if (!x) continue;
            int i = first(x);
            int missing = ((full >> i) << i) ^ x;
            if (missing) gaps[i].push_back(missing);
        }
    }

    int mapped(int x) const {
        int y = 0;
        for (; x; x &= x-1) y |= dest[first(x)];
        return y;
    }

    bool visit(const Target& a, int i, int y) {
        if (i < 0) return true;
        // y is the image of positions strictly above i. The chain requires
        // y plus the next bit. Other words with least bit i impose more tests.
        int choices = a.step[y];
        for (int z : gaps[i]) {
            if (!choices) return false;
            choices &= a.step[y ^ mapped(z)];
        }
        while (choices) {
            int b = choices & -choices;
            choices ^= b;
            dest[i] = b;
            if (visit(a, i-1, y | b)) return true;
        }
        return false;
    }

    bool contained(const Target& a) {
        for (int i = 1; i < n; ++i) if (count[i] > a.count[i]) return false;
        if (!visit(a, n-1, 0)) return false;

        // Check the entire inclusion directly, independently of the search.
        int seen = 0;
        for (int i = 0; i < n; ++i) {
            require(size(dest[i]) == 1 && !(dest[i] & seen));
            seen |= dest[i];
        }
        require(seen == full);
        for (int x : words) require(a.member.has(mapped(x)));
        return true;
    }

    bool brute(const Target& a) {
        for (int i = 0; i < n; ++i) dest[i] = 1 << i;
        do {
            bool ok = true;
            for (int x : words) if (!a.member.has(mapped(x))) {
                ok = false;
                break;
            }
            if (ok) return true;
        } while (std::next_permutation(dest.begin(), dest.begin()+n));
        return false;
    }
};

struct Library {
    std::vector<Pattern> patterns;
    List count;

    Library() : patterns(read(1, 1000)), count(patterns.size()) {}

    void check(const Target& a) {
        int hit = -1;
        for (int j = 0; j < int(patterns.size()); ++j) {
            bool ok = patterns[j].contained(a);
            if (n <= 6) require(ok == patterns[j].brute(a));
            if (ok && hit == -1) hit = j;
            if (ok && n > 6) break;
        }
        require(hit >= 0);
        ++count[hit];
    }
};

Mask edge(int i, int j) {
    require(0 <= i && i < j && j < n);
    return Mask(1) << (j*(j-1)/2 + i);
}

struct Matching {
    Mask edges = 0;
    Image image{};

    explicit Matching(const Row& r) {
        int occupied = 0;
        for (auto [i, j] : r) {
            int pair = (1 << i) | (1 << j);
            require(!(occupied & pair));
            occupied |= pair;
            edges |= edge(i, j);
        }
        for (int x = 0; x <= full; ++x) {
            int y = x;
            for (auto [i, j] : r) {
                if ((y >> i & 1) && !(y >> j & 1)) y ^= (1 << i) | (1 << j);
            }
            image[x] = y;
        }
    }
};

void generate(int left, Row& r, std::vector<Matching>& rows) {
    if (!left) {
        rows.emplace_back(r);
        return;
    }
    int i = first(left);
    left ^= 1 << i;
    generate(left, r, rows);
    for (int v = left; v; v &= v-1) {
        int j = first(v);
        r.emplace_back(i, j);
        generate(left ^ (1 << j), r, rows);
        r.pop_back();
    }
}

Mask active(const List& parent) {
    Mask result = 0;
    for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
        for (int x : parent) if ((x >> i & 1) && !(x >> j & 1)) {
            result |= edge(i, j);
            break;
        }
    }
    return result;
}
}  // namespace

int main() {
    n = read(3, max_n);
    full = (1 << n)-1;
    std::vector<Library> libraries(read(1, 64));
    int parents = read(1, 100000);
    Row r;
    std::vector<Matching> rows;
    generate(full, r, rows);

    int tried = 0, skipped = 0;
    for (int k = 0; k < parents; ++k) {
        List parent = read_words();
        Mask allowed = active(parent);
        for (const Matching& row : rows) {
            if (row.edges & ~allowed) {
                ++skipped;
                continue;
            }
            Target a;
            for (int x : parent) a.add(row.image[x]);
            require(a.member.has(0) && a.member.has(full));
            for (auto& library : libraries) library.check(a);
            ++tried;
        }
    }
    std::cin >> std::ws;
    require(std::cin.eof());
    require(tried + skipped == parents * int(rows.size()));
    std::cout << parents << ' ' << rows.size() << ' ' << tried << ' ' << skipped << '\n';
    for (auto& library : libraries) {
        require(std::accumulate(library.count.begin(), library.count.end(), 0) == tried);
        for (int c : library.count) std::cout << ' ' << c;
        std::cout << '\n';
    }
}
