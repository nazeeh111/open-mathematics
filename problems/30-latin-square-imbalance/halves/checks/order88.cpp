/*
 * Integer verification for the four blocks of order 44.
 * c++ -std=c++17 -O2 order88.cpp -o order88 && ./order88
 *
 * The exponent of 3 labels each element of the multiplicative group of F_89 modulo sign.
 * No assumption is made about the interleaving of the rank sets.
 */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
constexpr int m = 44;
constexpr int p = 89;
constexpr int low = 2610;
constexpr int high = 2612;
constexpr int allowance = 116;
constexpr int minimum_energy = 1276 - allowance;
constexpr int maximum_energy = 1364 + allowance;
using Integer = std::int64_t;
using Bits = std::uint64_t;
using Costs = std::array<int, m>;
using Weight = std::array<Integer, m>;
using Grid = std::array<std::array<Integer, m+1>, m+1>;

void require(bool success) {
    if (!success) throw std::runtime_error("verification failed");
}

int cardinality(Bits x) {
    int n = 0;
    while (x) {
        x &= x - 1;
        ++n;
    }
    return n;
}

struct Profile {
    // cost[i][j][s] is the number of separated ranks after i labels
    // from A and j from B at shift s in the exponent coordinates.
    Costs cost[m+1][m+1]{};
    Costs lower{}, upper{}, alternating{};

    void fill(const Costs& rank, int exponent, bool reverse_a, bool reverse_b) {
        std::array<Bits,m+1> left{};
        for (int i = 0; i <= m; ++i)
            for (int x = 0; x < m; ++x)
                if ((reverse_a ? m-1-rank[x] : rank[x]) < i)
                    left[i] |= Bits(1) << x;

        for (int s = 0; s < m; ++s) {
            std::array<Bits,m+1> right{};
            for (int j = 0; j <= m; ++j)
                for (int x = 0; x < m; ++x) {
                    int k = rank[(exponent*x+s)%m];
                    if ((reverse_b ? m-1-k : k) < j)
                        right[j] |= Bits(1) << x;
                }
            for (int i = 0; i <= m; ++i)
                for (int j = 0; j <= m; ++j)
                    cost[i][j][s] = cardinality(left[i]^right[j]);
            for (int t = 1; t <= 2*m; ++t) {
                int i = t/2, j = t-i;
                alternating[s] += cost[i][j][s]+cost[j][i][s];
            }
        }
    }

    void limits() {
        Grid pos{}, neg{};
        lower.fill(0);
        upper.fill(m*(2*m-1));
        for (int s = 0; s < m; ++s) {
            for (int w : {-1,0,1,2,3,4,6,9,15,24}) {
                for (int i = 0; i <= m; ++i)
                    for (int j = 0; j <= m; ++j) {
                        if (!i && !j) continue;
                        Integer v = 256*cost[i][j][s];
                        Integer price = w*(i-j)*(i-j);
                        auto previous = [=](const Grid& g) {
                            if (i == 0) return g[i][j-1];
                            if (j == 0) return g[i-1][j];
                            return std::min(g[i-1][j], g[i][j-1]);
                        };
                        pos[i][j] = previous(pos) + price + v;
                        neg[i][j] = previous(neg) + price - v;
                    }
                Integer shift = w*(w < 0 ? minimum_energy : maximum_energy);
                // Increase the lower or decrease the upper bound until
                // the first integer that meets the scaled inequality.
                while (256*lower[s] < pos[m][m]-shift) ++lower[s];
                while (-256*upper[s] < neg[m][m]-shift) --upper[s];
                require(lower[s] <= upper[s]);
            }
        }
    }
};

int separate(const Profile& one, const Profile& two, const Costs& index) {
    Weight w{};
    for (int s = 0; s < m; ++s)
        w[s] = one.alternating[s]+two.alternating[index[s]]-low-high;
    for (int round = 0; round <= 13; ++round) {
        Grid value{};
        bool take_a[m+1][m+1]{};
        for (int i = 0; i <= m; ++i)
            for (int j = 0; j <= m; ++j) {
                if (!i && !j) continue;
                // In a tie take the predecessor with smaller j.
                bool a = (j == 0) || (i && value[i-1][j] < value[i][j-1]);
                take_a[i][j] = a;
                value[i][j] = a ? value[i-1][j] : value[i][j-1];
                for (int s = 0; s < m; ++s)
                    value[i][j] += w[s]*(one.cost[i][j][s]+two.cost[i][j][index[s]]);
            }

        // Reconstruct an actual minimizing path, independently summing
        // its 44 distances before applying the weights.
        Costs d{};
        for (int i = m, j = m; i || j;) {
            for (int s = 0; s < m; ++s)
                d[s] += one.cost[i][j][s]+two.cost[i][j][index[s]];
            if (take_a[i][j]) --i;
            else --j;
        }
        Integer sum = 0, support = 0, magnitude = 0;
        for (int s = 0; s < m; ++s) {
            int endpoint = w[s] < 0 ? low : high;
            sum += w[s]*d[s];
            support += w[s]*endpoint;
            magnitude = std::max(magnitude, std::abs(w[s]));
            w[s] += d[s]-endpoint;
        }
        require(sum == value[m][m]);
        if (sum > support + allowance*magnitude) return round;
    }
    throw std::runtime_error("no strict separation for a retained choice");
}
}  // namespace

int main() {
    Costs rank{}, sorted_rank{};
    for (int i = 0, x = 1; i < m; ++i, x = x*3%p)
        rank[i] = std::min(x,p-x)-1;
    sorted_rank = rank;
    std::sort(sorted_rank.begin(), sorted_rank.end());
    for (int i = 0; i < m; ++i) require(sorted_rank[i] == i);

    std::vector<int> units;
    for (int x = 1; x < m; ++x) if (std::gcd(x,m) == 1) units.push_back(x);
    std::vector<Profile> profiles(4*units.size());
    int used = 0;
    for (int a : units)
        for (int flags = 0; flags < 4; ++flags) {
            Profile& t = profiles[used++];
            t.fill(rank,a,flags&1,flags&2);
            t.limits();
        }

    int total = 0, retained = 0;
    std::array<int,14> counts{};
    for (const Profile& t : profiles)
        for (const Profile& u : profiles)
            for (int r : units)
                for (int b = 0; b < m; ++b) {
                    ++total;
                    Costs image{};
                    int cost = 0;
                    for (int s = 0; s < m; ++s) {
                        int y = image[s] = (r*s+b)%m;
                        cost += std::max({0, t.lower[s]+u.lower[y]-high,
                                          low-t.upper[s]-u.upper[y]});
                        if (cost > allowance) break;
                    }
                    if (cost > allowance) continue;
                    ++retained;
                    ++counts.at(separate(t,u,image));
                }
    std::cout << total << " choices, " << retained << " after the interval test\n";
    std::cout << "First strict separations from round 0 through round 13\n";
    for (int c : counts) std::cout << c << ' ';
    std::cout << '\n';
    require(total == 5632000 && retained == 27200);
    require(std::accumulate(counts.begin(),counts.end(),0) == retained);
    require(counts == std::array<int,14>{0,7940,17692,1272,0,16,0,0,0,0,104,112,48,16});
}
