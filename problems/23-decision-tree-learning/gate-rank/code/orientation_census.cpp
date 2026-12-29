// Enumerate minimal failures of the two matroid orientations.
// Use the forbidden truth tables only at order three. At higher orders
// intersect the orientation sets of all one-pin restrictions.
// At seven bits run a half-open interval of low-cofactor indices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using std::vector;

struct Row {
    Word word;
    std::array<std::array<Word, 2>, 6> pins{};
    int allowed;
};

void check(bool ok) {
    if (!ok) throw std::logic_error("inconsistent enumeration");
}

// Bit 1 denotes a dependence test, bit 2 its Boolean dual.
int triples(Word f) {
    for (int x : {1, 2, 4}) {
        Word a = 0, b = 0;
        for (int z = 0; z < 8; ++z) {
            if ((z & x) && (z & (7 ^ x))) a |= Word(1) << z;
            if ((z & x) || ((z & (7 ^ x)) == (7 ^ x))) b |= Word(1) << z;
        }
        if (a == f) return 2;
        if (b == f) return 1;
    }
    return 3;
}

struct Totals {
    int mixed = 0, center = 0, middle = 0, other = 0;
    void inspect(int n, Word lo, Word hi) {
        ++mixed;
        int all = (1 << n)-1, half = 1 << (n-1);
        auto win = [=](int x) {
            return static_cast<bool>(((x < half ? lo : hi) >> (x % half)) & 1);
        };
        for (int c = 1; c <= half; c *= 2) {
            bool match = true;
            for (int x = 0; x <= all; ++x) {
                int rim = all ^ c;
                bool correct = ((x & c) && (x & rim)) || ((x & rim) == rim);
                if (win(x) != correct) { match = false; break; }
            }
            if (match) { ++center; return; }
        }
        if (n % 2) {
            int r = (n+1)/2, extra = -1, missing = -1, diff = 0;
            for (int x = 0; x <= all; ++x) {
                int weight = __builtin_popcount(static_cast<unsigned>(x));
                if (win(x) != (weight >= r)) {
                    ++diff;
                    if (weight == r-1) extra = x;
                    if (weight == r) missing = x;
                }
            }
            if (diff == 2 && extra >= 0 && missing == (extra ^ all)) {
                ++middle;
                return;
            }
        }
        ++other;
    }
};

int main(int argc, char** argv) {
    check(argc == 1 || argc == 3);
    vector<Row> pool{{0, {}, 3}, {1, {}, 3}};
    for (int n = 1; n <= 7; ++n) {
        const int shift = 1 << (n-1);
        std::unordered_map<Word, int> previous;
        for (auto& row : pool) check(previous.emplace(row.word, row.allowed).second);
        const int first = n == 7 && argc == 3 ? std::stoi(argv[1]) : 0;
        const int end = n == 7 && argc == 3 ? std::stoi(argv[2]) : int(pool.size());
        check(0 <= first && first < end && end <= int(pool.size()));
        vector<Row> next;
        Totals total;
        std::array<unsigned long long, 4> count{};
        for (int j = first; j < end; ++j) {
            const auto& a = pool[j];
            for (const auto& b : pool) {
                if (a.word & ~b.word) continue;
                Row entry{};
                int allowed = a.allowed & b.allowed;
                bool minimal = true;
                for (int i = 0; i < n-1; ++i) {
                    for (int h = 0; h < 2; ++h) {
                        Word u = a.pins[i][h] | (b.pins[i][h] << (shift/2));
                        entry.pins[i][h] = u;
                        auto result = previous.find(u);
                        if (result == previous.end()) { minimal = false; break; }
                        allowed &= result->second;
                    }
                    if (!minimal) break;
                }
                if (!minimal) continue;
                // At n=7 the complete truth table would need two words.
                if (n < 7) {
                    entry.word = a.word | (b.word << shift);
                    entry.pins[n-1] = {a.word, b.word};
                    entry.allowed = n == 3 ? triples(entry.word) : allowed;
                    allowed = entry.allowed;
                    if (allowed) next.push_back(entry);
                }
                ++count[allowed];
                if (!allowed) total.inspect(n, a.word, b.word);
            }
        }
        check(count[0] == static_cast<unsigned>(total.mixed));
        if (n >= 6) check(!total.other);
        std::cout << "{\"bits\":" << n << ",\"start\":" << first << ",\"stop\":" << end
                  << ",\"direct_only\":" << count[1] << ",\"dual_only\":" << count[2]
                  << ",\"both\":" << count[3] << ",\"minimal_mixed\":" << total.mixed
                  << ",\"center\":" << total.center << ",\"middle\":" << total.middle
                  << ",\"other\":" << total.other << "}" << std::endl;
        pool = std::move(next);
    }
}
