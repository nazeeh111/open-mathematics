// The ten-unit case. Two double positions are fixed in the projective plane.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using Word = std::array<int,10>;
using Point = std::array<int,3>;
using Map = std::array<int,31>;
using Rows = std::vector<Word>;
constexpr int inv[]{0,1,3,2,4};
std::vector<Point> points;
std::vector<Map> group;
std::vector<int> through[31];
int weight[31], lines[31];
Word chosen, u, b, c;
int total, first, high, vectors, planes, bounded;
constexpr int m = 10;

int index(Point p) {
    int a = *std::find_if(p.begin(),p.end(),[](int i){return i!=0;});
    for (int& h : p) h = h*inv[a]%5;
    auto i = std::find(points.begin(),points.end(),p);
    if (i==points.end()) throw std::logic_error("point");
    return int(i-points.begin());
}

int reduce(Rows& rows, std::vector<int>& pivots) {
    int r = 0;
    for (int j=0; j<m; ++j) {
        int i = r;
        while (i<int(rows.size()) && !rows[i][j]) ++i;
        if (i==int(rows.size())) continue;
        std::swap(rows[r],rows[i]);
        pivots.push_back(j);
        int a = inv[rows[r][j]];
        for (int& h : rows[r]) h = h*a%5;
        for (int k=0; k<int(rows.size()); ++k) if (k!=r) {
            int b = 5-rows[k][j];
            for (int l=0; l<m; ++l)
                rows[k][l] = (rows[k][l]+b*rows[r][l])%5;
        }
        ++r;
    }
    return r;
}

int lead(const Word& v) {
    return int(std::find_if(v.begin(),v.end(),[](int a){return a!=0;})-v.begin());
}

Word add(Word a, const Word& b0, int k) {
    for (int i=0; i<10; ++i) a[i]=(a[i]+k*b0[i])%5;
    return a;
}

// Product on a space of dimension six, with exponents as base-five digits.
void check(const Word& p, const Word& q, const Word& r) {
    ++planes;
    Rows W{u,b,c,p,q,r};
    for (int mask=1; mask<1024; ++mask) {
        int n = 0;
        Rows sub;
        for (int j=0; j<10; ++j) if ((mask>>j)&1) {
            Word v{};
            for (int i=0; i<6; ++i) v[i]=W[i][j];
            sub.push_back(v);
            ++n;
        }
        std::vector<int> piv;
        if (2*reduce(sub,piv)<n) return;
    }
    ++bounded;
    constexpr int size = 15625;
    std::vector<int> poly(size);
    poly[0] = 1;
    for (int j=0; j<10; ++j) {
        std::vector<int> next(size);
        for (int i=0; i<size; ++i) if (poly[i]) {
            int k = 1;
            for (const auto& v : W) {
                if (i/k%5<4) next[i+k]=(next[i+k]+poly[i]*v[j])%5;
                k *= 5;
            }
        }
        poly.swap(next);
    }
    for (int i=0; i<size; ++i) if (i%5>=3 && poly[i]) return;
    throw std::logic_error("both coefficients zero");
}

void spaces(const std::set<Word>& P) {
    if (P.size()<31) return;
    // Reduced echelon triples. Check each of the 31 projective points.
    for (const auto& p : P) for (const auto& q : P) {
        if (lead(p)>=lead(q) || p[lead(q)]) continue;
        bool ok = true;
        for (int i=1; i<5; ++i) if (!P.count(add(p,q,i))) ok=false;
        if (!ok) continue;
        for (const auto& r : P) {
            if (lead(q)>=lead(r) || p[lead(r)] || q[lead(r)]) continue;
            bool valid = true;
            for (int j=1; j<5 && valid; ++j) {
                if (!P.count(add(q,r,j))) valid=false;
                for (int i=0; i<5 && valid; ++i)
                    if (!P.count(add(add(p,q,i),r,j))) valid=false;
            }
            if (valid) check(p,q,r);
        }
    }
}

// For homogeneous products the exponent of Z is fixed by the degree.
using Table = std::array<std::array<int,5>,5>;
Table product(int a=-1) {
    Table f{};
    f[0][0] = 1;
    int d = 0;
    for (int k=0; k<m; ++k) if (k!=a) {
        ++d;
        for (int i=std::min(4,d); i>=0; --i)
            for (int j=std::min(4,d-i); j>=0; --j)
                f[i][j] = ((i ? u[k]*f[i-1][j] : 0) +
                           (j ? b[k]*f[i][j-1] : 0) + c[k]*f[i][j])%5;
    }
    return f;
}

// Test one more direction modulo the shortened code. The exponent
// of the new direction is 10-i-j-k in f[i][j][k].
int test(const Word& v) {
    int f[5][5][5]{};
    f[0][0][0] = 1;
    for (int h=0; h<10; ++h)
        for (int i=std::min(4,h+1); i>=0; --i)
            for (int j=std::min(4,h+1-i); j>=0; --j)
                for (int k=std::min(4,h+1-i-j); k>=0; --k)
                    f[i][j][k] = ((i ? u[h]*f[i-1][j][k] : 0) +
                                 (j ? b[h]*f[i][j-1][k] : 0) +
                                 (k ? c[h]*f[i][j][k-1] : 0) +
                                 v[h]*f[i][j][k])%5;
    for (int j=0; j<5; ++j) for (int k=0; k<5; ++k)
        if (3<=j+k && j+k<=6 && f[4][j][k]) return 0;
    if (f[4][2][0] || f[4][1][1] || f[4][0][2]) return 1;
    return 2;
}

void configuration() {
    ++total;
    for (int i=0; i<m; ++i) {
        auto p = points[chosen[i]];
        u[i] = p[0];
        b[i] = p[1];
        c[i] = p[2];
    }
    auto f = product();
    for (int j=2; j<=4; ++j) if (f[4][j]) return;
    ++first;
    Rows A(4);
    for (int i=0; i<10; ++i) {
        auto h = product(i);
        for (int j=1; j<=4; ++j) A[j-1][i] = h[4][j];
    }
    // Impose the four linear equations and work modulo span(u,b,c).
    Rows S{u,b,c};
    std::vector<int> piv;
    if (reduce(S,piv)!=3) throw std::logic_error("shortened rank");
    for (const auto& row : A) for (const auto& v : S)
        if (std::inner_product(row.begin(),row.end(),v.begin(),0)%5)
            throw std::logic_error("translation");
    for (int j : piv) {
        Word e{};
        e[j] = 1;
        A.push_back(e);
    }
    std::vector<int> dep, free;
    int d = reduce(A,dep);
    int count = 1;
    for (int i=0; i<m; ++i)
        if (std::find(dep.begin(),dep.end(),i)==dep.end()) {
            free.push_back(i);
            count *= 5;
        }
    std::set<Word> passed;
    int kept = 0;
    for (int n=1; n<count; ++n) {
        int a = n;
        while (a%5==0) a/=5;
        if (a%5!=1) continue;
        ++vectors;
        Word v{};
        a = n;
        for (int j : free) { v[j]=a%5; a/=5; }
        for (int i=0; i<d; ++i)
            v[dep[i]] = (5-std::inner_product(v.begin(),v.end(),A[i].begin(),0)%5)%5;
        int k = test(v);
        if (k) ++kept;
        if (k==2) {
            int a0 = inv[v[lead(v)]];
            for (int& w : v) w = w*a0%5;
            passed.insert(v);
        }
    }
    if (kept>=156) throw std::logic_error("too many directions");
    high = std::max(high,kept);
    spaces(passed);
}

bool minimal(int size) {
    for (const auto& g : group) {
        Word a{};
        for (int i=0; i<size; ++i) a[i] = g[chosen[i]];
        std::sort(a.begin(),a.begin()+size);
        if (std::lexicographical_compare(a.begin(),a.begin()+size,
                                         chosen.begin(),chosen.begin()+size))
            return false;
    }
    return true;
}

void add(int i, int w) {
    weight[i] += w;
    for (int h : through[i]) lines[h] += w;
}

void visit(int k) {
    // A nonminimal sorted prefix cannot start a minimal multiset.
    if ((k==1 || k==3 || k==6 || k==m) && !minimal(k)) return;
    if (k==m) { configuration(); return; }
    for (int j=(k ? chosen[k-1] : 0); j<31; ++j) {
        if (weight[j]>=2) continue;
        bool ok = true;
        for (int h : through[j]) if (lines[h]>=6) ok=false;
        if (!ok) continue;
        chosen[k] = j;
        add(j,1);
        visit(k+1);
        add(j,-1);
    }
}

void init() {
    for (int i=1; i<125; ++i) {
        Point p{i%5,i/5%5,i/25};
        if (*std::find_if(p.begin(),p.end(),[](int a){return a!=0;})==1)
            points.push_back(p);
    }
    if (points.size()!=31) throw std::logic_error("representatives");
    for (int i=0; i<31; ++i) for (int h=0; h<31; ++h)
        if (std::inner_product(points[i].begin(),points[i].end(),
                               points[h].begin(),0)%5==0) through[i].push_back(h);
    for (int a=1; a<5; ++a) for (int h=1; h<5; ++h)
        for (int s=0; s<5; ++s) for (int t=0; t<5; ++t)
            for (int i=1; i<=2; ++i) {
                Map g;
                for (int j=0; j<31; ++j) {
                    Point v = points[j];
                    g[j] = index({v[0],(a*v[i]+s*v[0])%5,(h*v[3-i]+t*v[0])%5});
                }
                group.push_back(g);
            }
    if (group.size()!=800) throw std::logic_error("group");
    add(index({0,1,0}),2);
    add(index({0,0,1}),2);
}
}

int main() {
    init();
    visit(0);
    std::cout<<"total "<<total<<", retained "<<first<<", vectors "<<vectors
             <<", maximum "<<high<<", planes "<<planes<<", bounded "<<bounded
             <<std::endl;
    if (total!=240451 || first!=3410 || vectors!=296460 ||
        high!=110 || planes!=1108 || bounded!=328)
        throw std::logic_error("unexpected search count");
}
