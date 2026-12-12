// Invert the two-layer coverage construction. Indices are zero-based.
#include <algorithm>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using Words = std::vector<int>;
using Row = std::vector<std::pair<int, int>>;
using Key = std::tuple<int, int, int>;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid inversion census");
}

Row read(int n) {
    int count = -1, used = 0;
    std::cin >> count;
    require(count >= 0 && count <= n/2);
    Row row;
    for (int k = 0; k < count; ++k) {
        int a, b;
        std::cin >> a >> b;
        require(std::cin && 0 <= a && a < b && b < n);
        int z = (1 << a) | (1 << b);
        require(!(used & z));
        used |= z;
        row.emplace_back(a, b);
    }
    return row;
}

int apply_row(int x, const Row& row, int omit = 0, int swap = 0) {
    for (auto [i, j] : row) {
        int a = x >> i & 1, b = x >> j & 1;
        if ((omit & 1) ? ((swap & 1) && a != b) : a > b)
            x ^= (1 << i) | (1 << j);
        omit >>= 1;
        swap >>= 1;
    }
    return x;
}

class Census {
    int n, limit, index;
    Row first, second;
    std::map<int, Words> initial;
    std::map<Key, Words> cache;
    std::vector<int> seen;
    int stamp = 0;

    const Words& one(int omit) {
        auto [it, fresh] = initial.try_emplace(omit);
        if (fresh) {
            Words& w = it->second;
            w.push_back(0);
            int free = (1 << n)-1;
            for (auto [i, j] : first) {
                if (!(omit & 1)) {
                    free ^= (1 << i) | (1 << j);
                    int count = int(w.size());
                    for (int k = 0; k < count; ++k) {
                        int x = w[k] | (1 << j);
                        w.push_back(x);
                        w.push_back(x | (1 << i));
                    }
                }
                omit >>= 1;
            }
            for (int i = 0; i < n; ++i) if (free >> i & 1) {
                int size = int(w.size());
                for (int k = 0; k < size; ++k) w.push_back(w[k] | (1 << i));
            }
        }
        return it->second;
    }

    const Words& two(int a, int b, int c) {
        auto [it, fresh] = cache.try_emplace(Key{a, b, c});
        if (fresh) {
            auto& v = it->second;
            ++stamp;
            for (int x : one(a)) {
                int y = apply_row(x, second, b, c);
                if (seen[y] != stamp) {
                    seen[y] = stamp;
                    v.push_back(y);
                }
            }
            std::sort(v.begin(), v.end());
        }
        return it->second;
    }

    int count(const Words& domain, const Row& row) {
        ++stamp;
        int total = 0;
        for (int x : domain) {
            int y = apply_row(x, row);
            if (seen[y] != stamp) {
                seen[y] = stamp;
                if (++total > limit) break;
            }
        }
        return total;
    }

    void undo(int serial, const Row& last, int a, int b, int c, int depth) {
        const auto& before = two(a, b, c);
        int size = count(before, last);
        if (size > limit) return;
        // Check that no sequence of two removals survives the cutoff.
        require(depth < 2);
        if (depth) std::cout << index << ' ' << serial << ' ' << a << ' '
                             << b << ' ' << c << ' ' << size << '\n';
        for (int k = 0; k < int(first.size()); ++k) {
            if (!(a >> k & 1)) undo(serial, last, a | (1 << k), b, c, depth+1);
        }
        if (a) return; // Undo the second-layer moves before the first-layer ones.
        for (int k = 0; k < int(second.size()); ++k) {
            if (b >> k & 1) continue;
            for (int reverse : {0, 1}) {
                int nc = c | (reverse << k), nb = b | (1 << k);
                const auto& after = two(a, nb, nc);
                if (std::includes(after.begin(), after.end(), before.begin(), before.end()))
                    undo(serial, last, a, nb, nc, depth+1);
            }
        }
    }

public:
    Census(int n, int limit, int index)
        : n(n), limit(limit), index(index), first(read(n)), second(read(n)), seen(1 << n) {}

    void run() {
        int cases;
        std::cin >> cases;
        require(std::cin && cases > 0 && cases <= 10000);
        for (int serial = 0; serial < cases; ++serial) {
            Row last = read(n);
            undo(serial, last, 0, 0, 0, 0);
        }
        std::cout << "done " << index << ' ' << cases << std::endl;
    }
};
} // namespace

int main() {
    int n, limit, index;
    while (std::cin >> n >> limit >> index) {
        require(n >= 4 && n <= 18 && 0 < limit && limit <= (1 << n));
        Census(n, limit, index).run();
    }
    return std::cin.eof() ? 0 : 1;
}
