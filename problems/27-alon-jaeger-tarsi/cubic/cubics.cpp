// Nine unit positions. The shortened code has dimension three.
// There are three marked double positions in the projective plane.
// Counts are for normalized multisets, not for orbits of full matrices.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using Point = std::array<int,3>;
using Word = std::array<int,9>;
using Map = std::array<int,31>;
using Rows = std::vector<Word>;
constexpr int inv[]{0,1,3,2,4};
std::vector<Point> points;
std::vector<int> through[31];
std::vector<Map> diagonal, affine;
int weight[31], lines[31];
Word chosen, x, y, z;
bool collinear;
int m, zeros;
int frames, first, extensions, weak, tight, limit, rank_min;
int span_min;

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

int rank(Rows rows) {
    std::vector<int> p;
    return reduce(rows,p);
}

// For homogeneous products the exponent of Z is fixed by the degree.
using Table = std::array<std::array<int,5>,5>;
Table product(int a=-1, int b=-1) {
    Table f{};
    f[0][0] = 1;
    int d = 0;
    for (int k=0; k<m; ++k) if (k!=a && k!=b) {
        ++d;
        for (int i=std::min(4,d); i>=0; --i)
            for (int j=std::min(4,d-i); j>=0; --j)
                f[i][j] = ((i ? x[k]*f[i-1][j] : 0) +
                           (j ? y[k]*f[i][j-1] : 0) + z[k]*f[i][j])%5;
    }
    return f;
}

// With one zero unit, translation at that position factors out.
// In the independent case the residual quadratic must vanish
// on a subspace of dimension at least r-1 in eight coordinates.
void quadratic() {
    if (collinear) throw std::logic_error("unexpected zero unit");
    Rows Q(8);
    for (int i=0; i<8; ++i) for (int j=0; j<i; ++j)
        Q[i][j] = Q[j][i] = product(i,j)[2][2];
    rank_min = std::min(rank_min,rank(Q));
    if (rank(Q)<4) throw std::logic_error("quadratic rank");
}

// Test one more direction modulo the shortened code. The exponent
// of the new direction is 9-i-j-k in f[i][j][k].
bool good(const Word& v) {
    int f[5][5][5]{};
    f[0][0][0] = 1;
    for (int h=0; h<9; ++h)
        for (int i=std::min(4,h+1); i>=0; --i)
            for (int j=std::min(4,h+1-i); j>=0; --j)
                for (int k=std::min(4,h+1-i-j); k>=0; --k)
                    f[i][j][k] = ((i ? x[h]*f[i-1][j][k] : 0) +
                                 (j ? y[h]*f[i][j-1][k] : 0) +
                                 (k ? z[h]*f[i][j][k-1] : 0) +
                                 v[h]*f[i][j][k])%5;
    if (collinear)
        return !f[4][2][0] && !f[4][1][1] && !f[4][0][2] &&
               !f[4][3][0] && !f[4][2][1] && !f[4][1][2] && !f[4][0][3];
    return !f[2][2][2] && !f[3][2][2] && !f[2][3][2] && !f[2][2][3];
}

void check_span(const Rows& passed) {
    // A rank-six space needs all 31 points of a projective plane.
    if (passed.size()<31) return;
    ++weak;
    if (passed.size()>31) throw std::logic_error("more than 31 points");
    if (rank(passed)>3) return;
    ++tight;
    Rows W = passed;
    for (Word v : {x,y,z}) W.push_back(v);
    if (rank(W)!=6) throw std::logic_error("rank of completion");
    int support = 0;
    // The ith coordinate occurs in a relation iff e_i is not in W.
    for (int i=0; i<9; ++i) {
        Word e{};
        e[i] = 1;
        W.push_back(e);
        if (rank(W)>6) ++support;
        W.pop_back();
    }
    if (support!=6)
        throw std::logic_error("support of three relations");
    std::cout<<"relation support "<<support<<'\n';
}

void cubic() {
    Rows A(6);
    for (int l=0; l<9; ++l) {
        Table f = product(l);
        int h = 0;
        if (collinear) {
            for (int j=0; j<=4; ++j) A[h++][l] = f[4][j];
        } else {
            for (int i=2; i<=4; ++i) for (int j=2; i+j<=6; ++j)
                A[h++][l] = f[i][j];
        }
    }
    // x,y,z must lie in the kernel of the linear constraints.
    for (const auto& row : A) for (const auto& v : {x,y,z})
        if (std::inner_product(row.begin(),row.end(),v.begin(),0)%5)
            throw std::logic_error("translation");
    int d = rank(A);
    span_min = std::min(span_min,d);
    if (collinear && d<2) throw std::logic_error("check rank not bounded");
    if (d>3) return;

    // Kill three pivot coordinates to work modulo <x,y,z>.
    Rows S{x,y,z};
    std::vector<int> piv;
    if (reduce(S,piv)!=3) throw std::logic_error("shortened rank");
    for (int j : piv) {
        Word e{};
        e[j] = 1;
        A.push_back(e);
    }
    std::vector<int> dep, free;
    if (reduce(A,dep)!=3+d) throw std::logic_error("complement");
    int count = 1;
    for (int i=0; i<9; ++i)
        if (std::find(dep.begin(),dep.end(),i)==dep.end()) {
            free.push_back(i);
            count *= 5;
        }
    Rows passed;
    for (int n=1; n<count; ++n) {
        int a = n;
        while (a%5==0) a/=5;
        if (a%5!=1) continue;
        ++extensions;
        Word v{};
        a = n;
        for (int j : free) { v[j]=a%5; a/=5; }
        for (int i=0; i<3+d; ++i)
            v[dep[i]] = (5-std::inner_product(v.begin(),v.end(),A[i].begin(),0)%5)%5;
        if (good(v)) passed.push_back(v);
    }
    limit = std::max(limit,int(passed.size()));
    check_span(passed);
}

void test() {
    ++frames;
    for (int i=0; i<m; ++i) {
        auto p = points[chosen[i]];
        x[i] = p[0];
        y[i] = p[1];
        z[i] = p[2];
    }
    Table f = product();
    if (collinear) {
        for (int j=m-8; j<=4; ++j) if (f[4][j]) return;
    } else {
        for (int i=2; i<=4; ++i) for (int j=2; j<=4; ++j)
            if (2<=m-i-j && m-i-j<=4 && f[i][j]) return;
    }
    ++first;
    if (zeros) quadratic();
    else cubic();
}

bool minimal(int size) {
    for (const auto& g : collinear ? affine : diagonal) {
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
    if (k==m) { test(); return; }
    for (int j=(k ? chosen[k-1] : 0); j<31; ++j) {
        if (weight[j]+zeros>=3) continue;
        bool ok = true;
        for (int h : through[j]) if (lines[h]+zeros>=7) ok=false;
        if (!ok) continue;
        chosen[k] = j;
        add(j,1);
        visit(k+1);
        add(j,-1);
    }
}

std::array<int,3> marked(bool line) {
    return {index({0,1,0}),index({0,0,1}),index(line ? Point{0,1,1}:Point{1,0,0})};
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
    Point p{0,1,2};
    do {
        for (int a=1; a<5; ++a) for (int b=1; b<5; ++b) {
            Map g;
            for (int i=0; i<31; ++i) {
                Point v = points[i];
                g[i] = index({v[p[0]],a*v[p[1]]%5,b*v[p[2]]%5});
            }
            diagonal.push_back(g);
        }
    } while (std::next_permutation(p.begin(),p.end()));

    auto spec = marked(true);
    for (int a=0; a<5; ++a) for (int b=0; b<5; ++b)
        for (int c=0; c<5; ++c) for (int d=0; d<5; ++d) if ((a*d-b*c)%5) {
            auto act = [&](int j, int e, int f) {
                Point v = points[j];
                return index({v[0],(e*v[0]+a*v[1]+b*v[2])%5,
                               (f*v[0]+c*v[1]+d*v[2])%5});
            };
            bool ok = true;
            for (int j : spec)
                if (std::find(spec.begin(),spec.end(),act(j,0,0))==spec.end())
                    ok = false;
            if (!ok) continue;
            for (int e=0; e<5; ++e) for (int f=0; f<5; ++f) {
                Map g;
                for (int j=0; j<31; ++j) g[j] = act(j,e,f);
                affine.push_back(g);
            }
        }
    if (diagonal.size()!=96 || affine.size()!=600) throw std::logic_error("group");
}

void run(bool line, int missing, int nf, int ni) {
    collinear = line;
    zeros = missing;
    m = 9-missing;
    frames = first = extensions = weak = tight = limit = 0;
    rank_min = span_min = 9;
    for (int i : marked(line)) add(i,2);
    visit(0);
    for (int i : marked(line)) add(i,-2);
    std::cout<<(line ? "line " : "basis ")<<missing<<" zero, normalized "<<frames
             <<", retained "<<first;
    if (!missing)
        std::cout<<", minimum linear rank "<<span_min<<", vectors "<<extensions
                 <<", maximum "<<limit<<", at least 31 "<<weak<<", planes "<<tight;
    else if (first) std::cout<<", minimum quadratic rank "<<rank_min;
    std::cout<<std::endl;
    if (missing && !line && rank_min!=4)
        throw std::logic_error("quadratic minimum");
    if (!missing && (span_min!=2 || limit!=31 ||
        extensions!=(line ? 29465 : 11812) || weak!=(line ? 28 : 4) ||
        tight!=(line ? 0 : 4)))
        throw std::logic_error("extension counts");
    if (frames!=nf || first!=ni) throw std::logic_error("unexpected search count");
}
}

int main() {
    init();
    run(false,1,120206,93);
    run(true,1,10927,0);
    run(true,0,146621,685);
    run(false,0,1348132,2240);
}
