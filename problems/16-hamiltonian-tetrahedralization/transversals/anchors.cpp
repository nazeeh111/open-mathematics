// clang++ -std=c++17 -O3 anchors.cpp -o /tmp/p16-anchors
// /tmp/p16-anchors > anchors.json
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Point = std::array<int64_t, 3>;
using Triangle = std::array<int, 3>;
using F = uint32_t;
constexpr F prime = 2147483647;
constexpr int size = 18;
constexpr int edge_count = size * (size-1) / 2;

static F add(F a, F b) {
    uint32_t v = a+b;
    return v >= prime ? v-prime : v;
}
static F sub(F a, F b) { return a >= b ? a-b : a+prime-b; }
static F mul(F a, F b) {
    uint64_t v = uint64_t(a)*b;
    return add(F(v & prime), F(v >> 31));
}
static F reduce(int64_t x) {
    int64_t v = x % prime;
    return F(v < 0 ? v+prime : v);
}

static int64_t orient(const Point& p, const Point& q, const Point& r, const Point& s) {
    Point a, b, c;
    for (int i = 0; i < 3; ++i) {
        a[i]=q[i]-p[i]; b[i]=r[i]-p[i]; c[i]=s[i]-p[i];
    }
    return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
           + a[2]*(b[0]*c[1]-b[1]*c[0]);
}

static uint64_t draw(uint64_t& state) {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30))*0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27))*0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static std::array<Point,size> generate(uint64_t seed) {
    constexpr int x[16] = {10000,9239,7071,3827,0,-3827,-7071,-9239,
                            -10000,-9239,-7071,-3827,0,3827,7071,9239};
    std::array<Point,size> p;
    for (int i=0; i<16; ++i) p[i] = {x[i],x[(i+12)%16],0};
    p[16] = {0,0,10000};
    p[17] = {0,0,-10000};
    for (auto& point : p)
        for (auto& coordinate : point) coordinate += int(draw(seed)%101)-50;
    return p;
}

static bool valid_hull(const std::array<Point,size>& p, std::vector<Triangle>& facets) {
    for (int i=0; i<size; ++i)
        for (int j=i+1; j<size; ++j)
            for (int k=j+1; k<size; ++k)
                for (int l=k+1; l<size; ++l)
                    if (!orient(p[i],p[j],p[k],p[l])) return false;
    for (int i=0; i<16; ++i) {
        for (int apex : {16,17}) {
            Triangle tri = {i, (i+1)%16, apex};
            int sign = 0;
            for (int j=0; j<size; ++j) {
                if (j == tri[0] || j == tri[1] || j == apex) continue;
                int cur = orient(p[tri[0]],p[tri[1]],p[apex],p[j]) > 0 ? 1 : -1;
                if (sign && sign != cur) return false;
                sign = cur;
            }
            // Listed in outward orientation (all other vertices on the negative side).
            if (sign > 0) std::swap(tri[0],tri[1]);
            facets.push_back(tri);
        }
    }
    return true;
}

struct Edge { int a,b; uint32_t mask; };
struct Extension {
    int index;
    std::array<F,3> vec, adj_times_vec;
    F quadratic;
};

static F dot(const std::array<F,3>& x, const std::array<F,3>& y) {
    return add(add(mul(x[0],y[0]),mul(x[1],y[1])),mul(x[2],y[2]));
}

static bool check_matchings(const std::array<Point,size>& p, uint64_t& inspected) {
    std::array<Edge,edge_count> e;
    std::array<std::array<F,edge_count>,edge_count> gram{};
    int index = 0;
    for (int a=0; a<size; ++a)
        for (int b=a+1; b<size; ++b)
            e[index++] = {a,b,(1u << a) | (1u << b)};
    for (int i=0; i<edge_count; ++i)
        for (int j=i+1; j<edge_count; ++j) {
            auto a=e[i], b=e[j];
            F entry = reduce(orient(p[a.a],p[a.b],p[b.a],p[b.b]));
            if (!(a.mask & b.mask) && entry == 0) return false;
            gram[i][j] = gram[j][i] = entry;
        }
    std::array<Extension,edge_count> ext;
    for (int i=0; i<edge_count; ++i) for (int j=i+1; j<edge_count; ++j) {
        if (e[i].mask & e[j].mask) continue;
        uint32_t pair = e[i].mask | e[j].mask;
        for (int k=j+1; k<edge_count; ++k) {
            if (pair & e[k].mask) continue;
            uint32_t used = pair | e[k].mask;
            F a=gram[i][j], b=gram[i][k], c=gram[j][k];
            F delta=mul(2,mul(a,mul(b,c)));
            // Adjugate of the 3-by-3 zero-diagonal block with off-diagonals a,b,c.
            F ab=mul(a,b), ac=mul(a,c), bc=mul(b,c);
            std::array<F,3> r0 = {sub(0,mul(c,c)),bc,ac};
            std::array<F,3> r1 = {bc,sub(0,mul(b,b)),ab};
            std::array<F,3> r2 = {ac,ab,sub(0,mul(a,a))};
            int count=0;
            for (int l=k+1; l<edge_count; ++l) {
                if (used & e[l].mask) continue;
                std::array<F,3> u = {gram[i][l],gram[j][l],gram[k][l]};
                std::array<F,3> v = {dot(r0,u),dot(r1,u),dot(r2,u)};
                ext[count++] = {l,u,v,dot(u,v)};
            }
            for (int l=0; l<count; ++l) for (int m=l+1; m<count; ++m) {
                const auto &u=ext[l], &v=ext[m];
                if (e[u.index].mask & e[v.index].mask) continue;
                F cross = sub(mul(delta,gram[u.index][v.index]),dot(u.adj_times_vec,v.vec));
                // delta * det(G5) = q(u) q(v) - cross^2.
                if (mul(u.quadratic,v.quadratic) == mul(cross,cross)) return false;
                ++inspected;
            }
        }
    }
    return true;
}

int main() {
    for (uint64_t seed=1;; ++seed) {
        auto p=generate(seed);
        std::vector<Triangle> facets;
        uint64_t inspected=0;
        if (!valid_hull(p,facets) || !check_matchings(p,inspected)) continue;
        if (inspected != 43758ull*945 || facets.size()!=32)
            throw std::runtime_error("enumeration count mismatch");
        std::cout << "{\n  \"seed\": " << seed << ",\n  \"prime\": " << prime
                  << ",\n  \"general_position_quadruples\": 3060,"
                  << "\n  \"five_secant_matchings\": " << inspected
                  << ",\n  \"rim\": [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],"
                  << "\n  \"apices\": [16,17],\n  \"vertices\": [";
        for (int i=0; i<size; ++i)
            std::cout << (i?",":"") << "\n    [" << p[i][0] << "," << p[i][1] << "," << p[i][2] << "]";
        std::cout << "\n  ],\n  \"facets\": [";
        for (size_t i=0; i<facets.size(); ++i)
            std::cout << (i?",":"") << "\n    [" << facets[i][0] << "," << facets[i][1] << "," << facets[i][2] << "]";
        std::cout << "\n  ]\n}\n";
        return 0;
    }
}
