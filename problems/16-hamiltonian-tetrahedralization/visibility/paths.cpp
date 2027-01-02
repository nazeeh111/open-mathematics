// Exhaust all strict forward paths without requiring extendibility.
// Standard C++17, no input files.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
#ifdef NDEBUG
#error This verification uses assertions.
#endif

namespace {
using Row = std::array<long long,4>;
using Flags = std::uint64_t;
using Mask = unsigned;
#ifndef AXIAL_LENGTH
#define AXIAL_LENGTH 5
#endif
constexpr int axis = AXIAL_LENGTH;
static_assert(axis==3 || axis==5);
constexpr int points = 14;
constexpr int cells = 878;
constexpr int views = axis==5 ? 3530 : 3289;
constexpr int words = (views + 63) / 64;
constexpr int volume = axis==5 ? 1200 : 576;
constexpr int target = axis==5 ? 1175 : 564;
using Set = std::bitset<cells>;

long long dot(const Row &a, const Row &b) {
    return std::inner_product(a.begin(), a.end(), b.begin(), 0LL);
}
Row negate(Row a) {
    for (auto &z : a) z = -z;
    return a;
}
Row reduce(Row a) {
    long long g=0;
    for (auto z:a) g=std::gcd(g,z);
    assert(g>0);
    for (auto &z : a) z /= g;
    return a;
}
// Signed maximal minors, perpendicular to all three rows.
Row normal(const Row &a, const Row &b, const Row &c) {
    Row v{};
    for (int i=0; i<4; ++i) {
        int j=(i+1)%4, k=(i+2)%4, l=(i+3)%4;
        v[i]=(i%2 ? -1 : 1) *
            (a[j]*(b[k]*c[l]-b[l]*c[k]) + a[k]*(b[l]*c[j]-b[j]*c[l])
             + a[l]*(b[j]*c[k]-b[k]*c[j]));
    }
    return v;
}

std::vector<Row> X;
struct Face {
    Row line;
    Mask positive=0, negative=0;
    bool outer() const {return !positive || !negative;}
};
std::map<Mask,Face> face;
struct Cell {
    Mask labels;
    int size;
    std::array<Mask,4> sides;
};
std::vector<Cell> cell;

void input() {
    for (int k=0; k<3; ++k) for (int i : {-axis,axis}) {
        Row v{0,0,0,1};
        v[k]=i;
        X.push_back(v);
    }
    for (int i : {-2,2}) for (int j : {-2,2}) for (int k : {-2,2})
        X.push_back({i,j,k,1});
    int boundary=0;
    long long total=0;
    for (int i=0; i<points; ++i) for (int j=i+1; j<points; ++j)
        for (int k=j+1; k<points; ++k) {
            Mask s=(1u<<i)|(1u<<j)|(1u<<k);
            Face &f=face[s];
            f.line=normal(X[i],X[j],X[k]);
            for (int h=0; h<points; ++h) {
                long long z=dot(f.line,X[h]);
                if (z>0) f.positive|=1u<<h;
                if (z<0) f.negative|=1u<<h;
                if (h>k && z) {
                    assert(std::abs(z)>=(axis==5 ? 20 : 9));
                    Mask m=s|(1u<<h);
                    cell.push_back({m,int(std::abs(z)),{s,m^(1u<<k),m^(1u<<j),m^(1u<<i)}});
                }
            }
            if (f.outer()) {
                assert((f.positive|f.negative|s)==(1u<<points)-1);
                assert((f.line[3]>0 && !f.negative) || (f.line[3]<0 && !f.positive));
                ++boundary;
                total+=std::abs(f.line[3]);
            }
        }
    assert(boundary==24 && total==volume && cell.size()==cells && face.size()==364);
    std::cout << "Boundary, sixfold volume, positive cells: "
              << boundary << ' ' << total << ' ' << cell.size() << '\n';
}

// For each private vertex, require a weak separator strict there.
bool fit(Mask a, Mask b) {
    Mask strict=0;
    for (const auto &entry:face) {
        const auto &f=entry.second;
        if ((!(a&f.positive) && !(b&f.negative)) ||
            (!(b&f.positive) && !(a&f.negative)))
            strict|=f.positive|f.negative;
        if (!((a^b)&~strict)) return true;
    }
    return false;
}
Set compatible[cells];
void pairs() {
    int count=0;
    for (int i=0; i<cells; ++i) for (int j=0; j<i; ++j) {
        if (!fit(cell[i].labels,cell[j].labels)) continue;
        compatible[i].set(j);
        compatible[j].set(i);
        ++count;
    }
    std::cout << "Compatible pairs: " << count << '\n';
}

const Row walls[4]={{1,-1,0,0},{0,1,-1,0},{0,0,1,0},{0,0,0,1}};
bool in_sector(const Row &a) {
    return a[0]>=a[1] && a[1]>=a[2] && a[2]>=0 && a[3]>=0;
}
std::vector<Row> planes, sample;

// All prospective extreme rays on a branch, including rays on its walls.
// Recurse only if both open half-spaces meet the current chamber.
void partition(const std::vector<Row> &rays, size_t start) {
    for (size_t j=start; j<planes.size(); ++j) {
        bool positive=false, negative=false;
        for (const Row &v:rays) {
            auto z=dot(v,planes[j]);
            positive|=z>0;
            negative|=z<0;
        }
        assert(positive || negative);
        if (!positive || !negative) continue;
        std::vector<Row> up, down;
        for (const Row &v:rays) {
            auto z=dot(v,planes[j]);
            if (z>=0) up.push_back(v);
            if (z<=0) down.push_back(v);
        }
        partition(up,j+1);
        partition(down,j+1);
        return;
    }
    Row a{};
    for (const Row &v:rays) for (int i=0;i<4;++i) a[i]+=v[i];
    for (const Row &w:walls) assert(dot(a,w)>0);
    for (const Row &f:planes) assert(dot(a,f)!=0);
    sample.push_back(a);
}

void chambers() {
    std::set<Row> lines;
    for (const auto &entry:face) {
        const auto &f=entry.second;
        if (!f.outer()) {
            Row v=reduce(f.line);
            lines.insert(std::min(v,negate(v)));
        }
    }
    planes.assign(lines.begin(),lines.end());
    std::vector<Row> all=planes;
    for (auto f:walls) all.push_back(f);
    std::set<Row> rays;
    for (size_t i=0;i<all.size();++i) for (size_t j=0;j<i;++j)
        for (size_t k=0;k<j;++k) {
            Row v=normal(all[i],all[j],all[k]);
            if (v==Row{}) continue;
            if (!in_sector(v)) v=negate(v);
            if (in_sector(v)) rays.insert(reduce(v));
        }
    partition(std::vector<Row>(rays.begin(),rays.end()),0);
    assert(sample.size()==views);
    std::cout << "Planes, candidate rays, chambers: " << planes.size()
              << ' ' << rays.size() << ' ' << sample.size() << std::endl;
}

struct Region {
    Flags live=0;
    Flags bits[words];
};
static_assert(words<=64);
void intersect(const Region &a,const Region &b,Region &out) {
    out.live=0;
    for (Flags live=a.live & b.live; live; live &= live-1) {
        const int k=__builtin_ctzll(live);
        Flags v=a.bits[k] & b.bits[k];
        if (!v) continue;
        out.bits[k]=v;
        out.live |= Flags(1)<<k;
    }
}

struct Exit {
    Region allowed{};
    std::vector<int> next;
};
std::vector<Exit> exits[cells];
void transitions() {
    for (int i=0; i<cells; ++i) for (Mask s:cell[i].sides) {
        auto &f=face.at(s);
        if (f.outer()) continue;
        Exit &e=exits[i].emplace_back();
        Row test=(cell[i].labels&f.positive) ? f.line : negate(f.line);
        for (int j=0; j<views; ++j) if (dot(sample[j],test)>0) {
            e.allowed.live |= Flags(1)<<(j/64);
            e.allowed.bits[j/64] |= Flags(1)<<(j%64);
        }
        for (int j=0; j<cells; ++j)
            if ((cell[j].labels&s)==s && compatible[i].test(j)) e.next.push_back(j);
    }
}

long long calls[100]{};
int best[100]{}, chain[100]{};
void extend(int last, const Set &available, const Region &region, int n, int used) {
    assert(n<100);
    used+=cell[last].size;
    ++calls[n];
    best[n]=std::max(best[n],used);
    assert(used<volume);
    chain[n]=last;
    if (used==target) {
        std::cout << "Order";
        for (int i=1; i<=n; ++i) std::cout << ' ' << cell[chain[i]].labels;
        std::cout << '\n';
    }
    Set candidates=available & compatible[last];
    Region section;
    for (const auto &e:exits[last]) {
        intersect(region,e.allowed,section);
        if (!section.live) continue;
        for (int j:e.next) if (candidates.test(j)) extend(j,candidates,section,n+1,used);
    }
}
}
int main() {
    input();
    pairs();
    chambers();
    transitions();
    Set all;
    all.set();
    Region region{};
    for (int i=0; i<views; ++i) {
        region.bits[i/64]|=Flags(1)<<(i%64);
        region.live|=Flags(1)<<(i/64);
    }
    for (int i=0; i<cells; ++i) extend(i,all,region,1,0);
    std::cout << "Length, paths, greatest sixfold volume\n";
    for (int i=1; i<100 && calls[i]; ++i)
        std::cout << i << ' ' << calls[i] << ' ' << best[i] << '\n';
    assert(*std::max_element(best,best+100)==target);
    assert(std::accumulate(calls,calls+100,0LL)==(axis==5 ? 226312825 : 265575242));
    std::cout << "Total paths: " << std::accumulate(calls,calls+100,0LL) << '\n';
}
