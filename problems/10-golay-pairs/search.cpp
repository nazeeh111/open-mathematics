// C++17. Decide existence of any binary mate for each ordered row tested.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Row = std::vector<int>;

int ac(const Row& row, int k) {
    int value = 0;
    for (int j = k; j < int(row.size()); ++j)
        value += row[j-k] * row[j];
    return value;
}

// Fill the two ends inwards. At every depth the longest newly
// determined lag can be tested without assigning any interior signs.
bool extend(Row& mate, const Row& target, int depth) {
    int n = mate.size();
    if (2 * depth >= n) {
        for (int k = 1; k < n; ++k)
            if (ac(mate, k) != target[k]) return false;
        return true;
    }
    int right = n - 1 - depth;
    for (int leftSign : {1,-1}) {
        if (depth == 0 && leftSign == -1) continue;  // global sign
        mate[depth] = leftSign;
        for (int rightSign : {1,-1}) {
            if (depth == right && leftSign != rightSign) continue;
            mate[right] = rightSign;
            if (right > 0 && ac(mate, right) != target[right]) continue;
            if (extend(mate, target, depth+1)) return true;
        }
    }
    return false;
}

bool findMate(const Row& row, Row& mate) {
    Row target(row.size());
    for (int k = 1; k < int(row.size()); ++k) target[k] = -ac(row,k);
    mate.assign(row.size(), 0);
    return extend(mate, target, 0);
}

int main() {
    // Compare the decision with all pairs at each small length.
    for (int n = 1; n <= 8; ++n) {
        std::vector<Row> rows;
        for (int bits = 0; bits < (1 << n); ++bits) {
            Row row(n);
            for (int i = 0; i < n; ++i) row[i] = (bits >> i & 1) ? -1 : 1;
            rows.push_back(row);
        }
        for (const Row& row : rows) {
            bool brute = std::any_of(rows.begin(), rows.end(), [&](const Row& other) {
                for (int k = 1; k < n; ++k)
                    if (ac(row,k) + ac(other,k) != 0) return false;
                return true;
            });
            Row mate;
            if (findMate(row,mate) != brute) return 2;
        }
    }
    // Wu and Peng, Theorem 1. Decimal masks with index zero at the low bit.
    const std::array<std::string,4> masks = {
        "13744997680842415080923329506062", "45131587558751544818782230567518",
        "332314219766687667179629462853", "55103358605353619565033847182206"};
    constexpr int n = 106;
    for (const auto& decimal : masks) {
        __uint128_t mask = 0;
        for (char digit : decimal) mask = mask * 10 + (digit-'0');
        int checked = 0;
        for (int step = 1; step < n/2; ++step) {
            if (std::gcd(step,n) != 1) continue;
            for (int offset = 0; offset < n; ++offset) {
                Row row(n), mate;
                for (int i = 0; i < n; ++i) {
                    int j = (step*i+offset)%n;
                    row[i] = (mask >> j & 1) ? -1 : 1;
                }
                if (findMate(row,mate)) {
                    std::cout << "Witness at step " << step << " offset " << offset << '\n';
                    for (const auto& sequence : {row,mate}) {
                        for (auto x : sequence) std::cout << (x==1 ? '+' : '-');
                        std::cout << '\n';
                    }
                    return 1;
                }
                ++checked;
            }
        }
        std::cout << decimal << "  tested=" << checked << "  mates=0\n";
    }
}
