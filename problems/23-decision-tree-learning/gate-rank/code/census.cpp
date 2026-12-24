// Compare two local tests for the root of a minimum-leaf tree.
// C++17. For the final layer choose a half-open range of 5-bit low cofactors.
// The full census has 7,581 such rows. There is no stored 6-bit layer.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using std::min;
using std::max;

struct Score {
    int primes, leaves;
};
std::array<Word, 6> low{};
std::array<Word, 7> full{};
std::array<std::unordered_map<Word, Score>, 6> memo;

void initialize() {
    for (int i = 0; i < 6; ++i) {
        for (int x = 0; x < 64; ++x) {
            if (!(x & (1 << i))) low[i] |= Word(1) << x;
        }
        full[i] = (Word(1) << (1 << i)) - 1;
    }
    full[6] = ~Word(0);
}

Word pin(Word f, int n, int i, int b) {
    int width = 1 << i;
    Word z = 0, mask = (Word(1) << width) - 1;
    for (int k = 0; k < (1 << n); k += 2 * width)
        z |= ((f >> (k + b * width)) & mask) << (k / 2);
    return z;
}

int extrema(Word f, int n) {
    Word opposite = full[n] ^ f;
    Word p = f, q = opposite;
    for (int i = 0; i < n; ++i) {
        int w = 1 << i;
        p &= ~((f & low[i]) << w);
        q &= ~((opposite & ~low[i]) >> w);
    }
    int total = 0;
    for (Word m = p | q; m; m &= m - 1) ++total;
    return total;
}

bool dominates(Word f, int i, int j) {
    Word both_zero = low[i] & low[j];
    return !(both_zero & (f >> (1 << j)) & ~(f >> (1 << i)));
}

bool maximal(Word f, int n, int i) {
    for (int j = 0; j < n; ++j)
        if (i != j && dominates(f, j, i) && !dominates(f, i, j)) return false;
    return true;
}

struct Row {
    int count = 0, tight = 0, traps = 0, positive_loss = 0, dominated = 0, excess = 0;

    Score inspect(Word f, int n) {
        ++count;
        int H = extrema(f, n);
        if (!f || f == full[n]) {
            if (H != 1) throw std::logic_error("constant");
            ++tight;
            return {1, 1};
        }
        // Any root has cost at most 2^n <= 64.
        int L = 65, min_delta = 65, best = 65, worst_zero = 0, by_maximal = 65;
        for (int i = 0; i < n; ++i) {
            Word u = pin(f, n, i, 0), v = pin(f, n, i, 1);
            if (u == v) continue;
            Score a = memo[n-1].at(u), b = memo[n-1].at(v);
            int price = a.leaves + b.leaves;
            int delta = a.primes + b.primes - H;
            if (delta < 0) throw std::logic_error("prime bound");
            L = min(L, price);
            if (delta < min_delta) {
                best = 65;
                min_delta = delta;
            }
            if (delta == min_delta) best = min(best, price);
            if (delta == 0) worst_zero = max(worst_zero, price);
            if (maximal(f, n, i)) by_maximal = min(by_maximal, price);
        }
        if (L == 65 || L < H || by_maximal == 65) throw std::logic_error("optimum");
        excess = max(excess, L-H);
        tight += (H == L);
        traps += (H == L && worst_zero > L);
        positive_loss += (best > L);
        dominated += (by_maximal > L);
        return {H, L};
    }

    void print(int n, int start, int stop) const {
        std::cout << "{\"n\":" << n << ",\"start\":" << start << ",\"stop\":" << stop
                  << ",\"tables\":" << count << ",\"tight\":" << tight
                  << ",\"tight_zero_traps\":" << traps << ",\"minimum_delta_loss\":" << positive_loss
                  << ",\"all_optimal_dominated\":" << dominated << ",\"max_excess\":" << excess
                  << "}" << std::endl;
    }
};

int main(int argc, char** argv) {
    if (argc != 1 && argc != 3) throw std::invalid_argument("usage: census [start stop]");
    int first = (argc == 1 ? 0 : std::stoi(argv[1]));
    int end = (argc == 1 ? 7581 : std::stoi(argv[2]));
    if (first < 0 || end > 7581 || first >= end) throw std::invalid_argument("bad range");
    initialize();
    std::vector<Word> prev{0, 1};
    memo[0][0] = memo[0][1] = {1, 1};
    for (int n = 1; n <= 6; ++n) {
        if (n == 6 && prev.size() != 7581) throw std::logic_error("previous layer");
        int start = (n == 6 ? first : 0), stop = (n == 6 ? end : int(prev.size()));
        Row stats;
        std::vector<Word> next;
        for (int i = start; i < stop; ++i) {
            Word a = prev[i];
            for (Word b : prev) {
                if (a & ~b) continue;
                Word f = a | (b << (1 << (n-1)));
                Score value = stats.inspect(f, n);
                if (n < 6) {
                    next.push_back(f);
                    memo[n][f] = value;
                }
            }
        }
        stats.print(n, start, stop);
        prev.swap(next);
    }
}
