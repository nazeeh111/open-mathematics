// C++17. Print the (3,4) charts surviving all two-edge forest tests.
// Entries in each chart encode residues in base five, least digit first.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Point = std::array<int,3>;
using Bits = std::vector<std::uint64_t>;

int residue(int x) { return (x % 5 + 5) % 5; }

Point difference(Point a, Point b) {
    for (int j = 0; j < 3; ++j) a[j] = residue(a[j] - b[j]);
    return a;
}

struct Forest {
    int a, b, c, d;
    std::vector<int> components;
};

std::vector<Forest> forests() {
    std::vector<std::pair<int,int>> edges;
    for (int i = 0; i < 7; ++i)
        for (int j = i+1; j < 7; ++j) edges.emplace_back(i,j);

    std::vector<Forest> result;
    for (unsigned i = 0; i < edges.size(); ++i) {
        for (unsigned j = i+1; j < edges.size(); ++j) {
            auto [a,b] = edges[i];
            auto [c,d] = edges[j];
            int parent[7];
            std::iota(parent, parent+7, 0);
            auto root = [&](int x) {
                while (x != parent[x]) x = parent[x];
                return x;
            };
            parent[root(a)] = root(b);
            parent[root(c)] = root(d);
            Forest f{a,b,c,d,{}};
            for (int x = 0; x < 7; ++x)
                if (root(x) == x) f.components.push_back(x);
            result.push_back(f);
        }
    }
    return result;
}

int area(Point u, Point v) {
    return residue(u[0]*v[1] - u[1]*v[0]);
}

int volume(Point u, Point v, Point h) {
    return residue(h[0]*(u[1]*v[2]-u[2]*v[1]) +
                   h[1]*(u[2]*v[0]-u[0]*v[2]) +
                   h[2]*(u[0]*v[1]-u[1]*v[0]));
}

bool first_in_orbit(const std::array<int,3>& codes, const std::array<Point,7>& right) {
    // The three variable rows are sorted by the caller. Relabel their four
    // coordinate positions too. The omitted last coordinate makes the sum one.
    std::array<int,4> perm{0,1,2,3};
    do {
        std::array<int,3> ordered;
        for (int i = 0; i < 3; ++i) {
            auto [x,y,z] = right[i];
            int full[4] = {x,y,z,residue(1-x-y-z)};
            ordered[i] = full[perm[0]] + 5*full[perm[1]] + 25*full[perm[2]];
        }
        std::sort(ordered.begin(), ordered.end());
        if (ordered < codes) return false;
    } while (std::next_permutation(perm.begin(), perm.end()));
    return true;
}

int main() {
    constexpr int count = 25*25*25*25;
    constexpr int blocks = (count+63)/64;
    auto tests = forests();
    // For each forest, build the bitset of forward charts whose two edge
    // differences are dependent in the projected input plane.
    std::vector<Bits> dependent(tests.size(), Bits(blocks,0));
    std::array<Point,7> left{{{1,0,0},{0,1,0},{0,0,0}}};
    for (int code = 0; code < count; ++code) {
        int n = code;
        for (int i = 3; i < 7; ++i) {
            left[i] = {n%5, (n/5)%5, 0};
            n /= 25;
        }
        for (unsigned i = 0; i < tests.size(); ++i) {
            const auto& f = tests[i];
            if (!area(difference(left[f.a],left[f.b]), difference(left[f.c],left[f.d])))
                dependent[i][code/64] |= std::uint64_t(1) << (code%64);
        }
    }
    std::array<Point,7> right{{{},{},{},{1,0,0},{0,1,0},{0,0,1},{0,0,0}}};
    Bits live(blocks);
    int charts = 0;
    for (int r = 0; r < 125; ++r) for (int s = r; s < 125; ++s) for (int t = s; t < 125; ++t) {
        std::array<int,3> codes{r,s,t};
        for (int i = 0; i < 3; ++i)
            right[i] = {codes[i]%5,(codes[i]/5)%5,codes[i]/25};
        if (!first_in_orbit(codes,right)) continue;
        std::fill(live.begin(), live.end(), ~std::uint64_t(0));
        live.back() = (std::uint64_t(1) << (count%64))-1;
        for (unsigned i = 0; i < tests.size(); ++i) {
            const auto& f = tests[i];
            Point sum{};
            for (int root : f.components)
                for (int p = 0; p < 3; ++p) sum[p] += right[root][p];
            if (!volume(difference(right[f.a],right[f.b]),difference(right[f.c],right[f.d]),sum))
                continue;
            std::uint64_t any = 0;
            for (int w = 0; w < blocks; ++w) any |= (live[w] &= dependent[i][w]);
            if (!any) break;
        }
        for (int w = 0; w < blocks; ++w)
            for (auto bits = live[w]; bits; bits &= bits-1) {
                auto index = __builtin_ctzll(bits);
                std::cout << r << ' ' << s << ' ' << t << ' ' << 64*w+index << '\n';
                ++charts;
            }
    }
    std::cerr << tests.size() << " forests, " << charts << " chart representatives\n";
    return charts == 709 ? 0 : 1;
}
