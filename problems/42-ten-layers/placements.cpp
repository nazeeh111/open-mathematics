// Enumerate the ordered placements of two cubes and a sorted pair.
// The final table says which words at the cut fail in a fixed suffix.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <vector>

using Word = unsigned;
using Row = std::array<Word, 20>;
using Wide = std::uint64_t;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid placement data");
}

int main() {
    int n, bound, size, count, extensions, paired;
    std::cin >> n >> bound >> size >> count >> extensions >> paired;
    require(paired == 0 || paired == 1);
    require(n == 6 || n == 10 || n == 18);
    int m = n/2-1;
    require(0 < size && size <= 20 && 0 < count && count <= 12);
    require(0 < extensions && extensions <= 8);
    std::vector<Row> weight(count), layout(extensions);
    Row cheap;
    cheap.fill(256);
    for (auto& v : weight) {
        unsigned total = 0;
        for (int i = 0; i < size; ++i) {
            std::cin >> v[i];
            require(v[i] > 0);
            cheap[i] = std::min(cheap[i], v[i]);
            total += v[i];
        }
        require(total == (1u << m));
    }
    for (auto& v : layout) {
        for (int i = 0; i < size; ++i) {
            std::cin >> v[i];
            require(v[i] < (1u << m));
        }
    }
    Word all = (1u << n)-1;
    std::vector<int> wrong(all+1);
    for (int& b : wrong) { std::cin >> b; require(b == 0 || b == 1); }
    require(bool(std::cin));
    std::vector<int> start(all+1, -1);
    std::vector<Row> placed;
    for (Word s = 0; s <= all; ++s) {
        if (__builtin_popcount(s) != m) continue;
        start[s] = int(placed.size());
        std::array<Word,256> expansion{};
        int len = 1;
        for (Word p = s; p; p &= p-1) {
            for (int i = 0; i < len; ++i) expansion[len+i] = expansion[i] | (p & -p);
            len *= 2;
        }
        for (const auto& v : layout) {
            Row words{};
            for (int i = 0; i < size; ++i) words[i] = expansion[v[i]];
            placed.push_back(words);
        }
    }
    // Check the largest products first. The lower bound minimizes each
    // multiplicity separately, before requiring one schedule per block.
    std::vector<std::tuple<int,int,int>> tests;
    for (int i = 0; i < size; ++i) for (int j = 0; j < size; ++j)
        tests.emplace_back(-int(cheap[i]*cheap[j]),i,j);
    std::sort(tests.begin(), tests.end());
    struct Miss { int i, j, multiplicity; };
    std::array<Miss,400> misses;
    Wide splits = 0, layouts = 0, live = 0, winners = 0;
    std::array<int,6> answer{};
    int minimum = bound;
    for (Word high = 2; high <= all; high *= 2) {
        for (Word low = 1; low < high; low *= 2) {
            Word pair = low | high, rest = all ^ pair;
            std::vector<int> charge(all+1);
            for (Word a = rest; ; a = (a-1) & rest) {
                charge[a] = wrong[a] + wrong[a|high] + wrong[a|pair]
                          + wrong[a|(paired ? high : low)];
                if (!a) break;
            }
            for (Word a = rest; a; a = (a-1) & rest) {
                Word b = rest ^ a;
                if (a >= b || start[a] < 0) continue;
                require(start[b] >= 0);
                ++splits;
                for (int i = 0; i < extensions; ++i) for (int j = 0; j < extensions; ++j) {
                    const Row& x = placed[start[a]+i];
                    const Row& y = placed[start[b]+j];
                    ++layouts;
                    int total = 0, found = 0;
                    for (auto [cost, r, s] : tests) {
                        int w = charge[x[r] | y[s]];
                        if (!w) continue;
                        total -= cost*w;
                        if (total > minimum) break;
                        misses[found++] = {r, s, w};
                    }
                    if (total > minimum) continue;
                    ++live;
                    for (int u = 0; u < count; ++u) for (int v = 0; v < count; ++v) {
                        int score = 0;
                        for (int k = 0; k < found; ++k) {
                            auto [r, s, w] = misses[k];
                            score += int(weight[u][r]*weight[v][s])*w;
                            if (score > minimum) break;
                        }
                        if (score < minimum) { minimum = score; winners = 0; }
                        if (score == minimum && ++winners == 1)
                            answer = {int(a),int(b),i,j,u,v};
                    }
                }
            }
        }
    }
    std::cout << splits << ' ' << layouts << ' ' << live << ' ' << minimum << ' ' << winners;
    for (int x : answer) std::cout << ' ' << x;
    std::cout << std::endl;
}
