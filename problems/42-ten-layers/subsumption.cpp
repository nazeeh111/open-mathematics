// Inclusion up to relabeling, with necessary tests on each pair of columns.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N = 18;
using List = std::vector<int>;
using Domains = std::array<int, N>;
struct Counts {
    int bucket[4][N+1]{};
    bool fits(const Counts& other, int n) const {
        for (int pattern = 0; pattern < 4; ++pattern)
            for (int w = 0; w <= n; ++w)
                if (bucket[pattern][w] > other.bucket[pattern][w]) return false;
        return true;
    }
};

struct Image {
    int n;
    List words;
    std::vector<bool> member;
    Counts columns[N][N];

    Image(int n, const List& words, int complement)
        : n(n), member(1 << n, false) {
        for (int a : words) {
            int x = a ^ complement;
            if (x < 0 || x >= (1 << n) || member[x])
                throw std::runtime_error("invalid set item");
            member[x] = true;
            this->words.push_back(x);
            int w = __builtin_popcount(x);
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
                int pattern = ((x >> i & 1) << 1) | (x >> j & 1);
                columns[i][j].bucket[pattern][w]++;
            }
        }
    }
};

struct Inclusion {
    const Image &source, &target;
    int n;
    List dest;
    Inclusion(const Image& a, const Image& b)
        : source(a), target(b), n(a.n), dest(n, -1) {}

    bool search(Domains candidates, int left) {
        if (!left) {
            for (int x : source.words) {
                int y = 0;
                for (; x; x &= x-1) y |= 1 << dest[__builtin_ctz(x)];
                if (!target.member[y]) return false;
            }
            return true;
        }
        int i = -1;
        for (int r = left; r; r &= r-1) {
            int k = __builtin_ctz(r);
            if (i < 0 || __builtin_popcount(candidates[k]) < __builtin_popcount(candidates[i]))
                i = k;
        }
        left ^= 1 << i;
        for (int choices = candidates[i]; choices; choices &= choices-1) {
            int j = __builtin_ctz(choices);
            Domains next = candidates;
            bool possible = true;
            for (int r = left; r; r &= r-1) {
                int k = __builtin_ctz(r);
                next[k] &= ~(1 << j);
                for (int b = next[k]; b; b &= b-1) {
                    int l = __builtin_ctz(b);
                    if (!source.columns[i][k].fits(target.columns[j][l], n))
                        next[k] ^= 1 << l;
                }
                if (!next[k]) { possible = false; break; }
            }
            dest[i] = j;
            if (possible && search(next, left)) return true;
        }
        return false;
    }

    bool run() {
        Domains allowed{};
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j)
                if (source.columns[i][i].fits(target.columns[j][j], n))
                    allowed[i] |= 1 << j;
            if (!allowed[i]) return false;
        }
        return search(allowed, (1 << n)-1);
    }
};
} // namespace

int main() {
    int n, count;
    std::cin >> n >> count;
    if (!std::cin || n < 2 || n > N || count < 1 || count > 300) return 1;
    std::vector<Image> images;
    images.reserve(2*count);
    for (int i = 0; i < count; ++i) {
        int size;
        std::cin >> size;
        if (!std::cin || size <= 0 || size > (1 << n)) return 1;
        List words(size);
        for (int& x : words) std::cin >> x;
        if (!std::cin) return 1;
        images.emplace_back(n, words, 0);
        images.emplace_back(n, words, (1 << n)-1);
    }
    for (int i = 0; i < count; ++i) {
        int total = 0;
        for (int j = 0; j < count; ++j) {
            if (i == j || images[2*i].words.size() >= images[2*j].words.size()) continue;
            ++total;
            for (int flip : {0, 1}) {
                Inclusion test(images[2*i+flip], images[2*j]);
                if (test.run()) {
                    std::cout << i << ' ' << j << ' ' << flip;
                    for (int x : test.dest) std::cout << ' ' << x;
                    std::cout << '\n';
                    break;
                }
            }
        }
        std::cout << "row " << i << ' ' << total << std::endl;
    }
}
