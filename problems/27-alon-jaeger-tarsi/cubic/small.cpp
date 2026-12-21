// Coefficient tests on seven, eight and nine columns in PG(3,5).
// The normalization and incidence test extend residues/nine.cpp.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int n = 156;
using Vec = std::array<int,4>;
using Set = std::vector<int>;
using Mask = std::array<int,9>;
using Row = std::array<int,5>;
std::vector<Vec> points;
std::array<Set,n> planes;
int dot[n][n], normals[n][n][2], count[n], chosen[9];
std::vector<std::array<int,n>> group;
std::vector<Mask> plain, extra;
long long rank7[5], total8, singular8, rank9[6];
constexpr int inv[] = {0,1,3,2,4};

int index(Vec x) {
    auto pos = std::find(points.begin(),points.end(),x);
    if (pos==points.end()) throw std::logic_error("missing point");
    return int(pos-points.begin());
}

void update(int x, int sign) {
    for (int h : planes[x]) count[h] += sign;
}

bool allowed(int x, int m) {
    for (int h : planes[x]) if (count[h]>=4) return false;
    for (int i=0; i<m; ++i) for (int j=0; j<i; ++j) {
        auto h = normals[chosen[i]][chosen[j]];
        if (!dot[x][h[0]] && !dot[x][h[1]]) return false;
    }
    return true;
}

struct Basis {
    int dim = 0;
    std::array<Row,5> pivot{};
    void add(Row v) {
        for (int i=0; i<5; ++i) {
            int a = v[i]%5;
            if (!a) continue;
            if (!pivot[i][i]) {
                for (int j=i; j<5; ++j) pivot[i][j] = v[j]%5*inv[a]%5;
                ++dim;
                return;
            }
            for (int j=i; j<5; ++j) v[j] = (v[j]+(5-a)*pivot[i][j])%5;
        }
    }
};

void seven() {
    // Matrix of the bilinear form, padded with a zero column.
    std::array<Row,4> Q{};
    for (int y=0; y<n; ++y) {
        int p = 1;
        for (int i=0; i<7 && p; ++i) p = p*dot[y][chosen[i]]%5;
        if (!p) continue;
        for (int i=0; i<4; ++i) for (int j=0; j<4; ++j)
            Q[i][j] += p*p*points[y][i]*points[y][j];
    }
    Basis B;
    for (auto v : Q) B.add(v);
    if (B.dim<3) throw std::logic_error("low bilinear rank");
    ++rank7[B.dim];
}

void eight() {
    ++total8;
    int total = 0;
    std::array<Vec,8> R{};
    for (int y=0; y<n; ++y) {
        int p = 1;
        for (int i=0; i<8 && p; ++i) p = p*dot[y][chosen[i]]%5;
        if (!p) continue;
        total += p*p;
        for (int i=0; i<8; ++i) {
            int a = p*p*inv[dot[y][chosen[i]]]%5;
            for (int j=0; j<4; ++j) R[i][j] += a*points[y][j];
        }
    }
    if (total%5) return;
    ++singular8;
    for (auto v : R) for (int a : v) if (a%5) return;
    throw std::logic_error("zero first variation");
}

// Degree 17. Every exponent is at most two except for at most one three.
void masks(Mask& e, int i, int degree, bool raised) {
    if (i==9) {
        if (degree==17) (raised ? extra : plain).push_back(e);
        return;
    }
    if (degree+2*(9-i)+int(!raised)<17) return;
    for (int h=0; h<=2+int(!raised) && degree+h<=17; ++h) {
        e[i] = h;
        masks(e,i+1,degree+h,raised || h==3);
    }
}

// Heights of the first four columns are zero. The other five
// coefficients come from the first order term in the last variable.
Row derivative(const Mask& e) {
    Row v{};
    for (int y=0; y<n; ++y) {
        int p = 1, hole = -1;
        for (int j=0; j<9 && p; ++j) if (e[j]) {
            int a = dot[y][chosen[j]];
            if (!a) {
                if (e[j]>1 || hole>=0 || j<4) p = 0;
                hole = j;
            } else {
                for (int i=0; i<e[j]; ++i) p = p*a%5;
            }
        }
        if (!p) continue;
        if (hole>=0) v[hole-4] += p;
        else for (int j=4; j<9; ++j)
            v[j-4] += p*e[j]*inv[dot[y][chosen[j]]];
    }
    return v;
}

void nine() {
    // The last four were selected in descending order.
    Vec a{chosen[8],chosen[7],chosen[6],chosen[5]};
    for (const auto& perm : group) {
        Vec b{perm[a[0]],perm[a[1]],perm[a[2]],perm[a[3]]};
        std::sort(b.begin(),b.end());
        if (b<a) return;
    }
    Basis B;
    for (auto e : plain) B.add(derivative(e));
    ++rank9[B.dim];
    if (B.dim==5) return;
    for (auto e : extra) {
        B.add(derivative(e));
        if (B.dim==5) return;
    }
    throw std::logic_error("invisible height");
}

void search(int m, int size, Set candidates) {
    if (m==size) {
        if (size==7) seven();
        if (size==8) eight();
        if (size==9) nine();
        return;
    }
    while (int(candidates.size())>=size-m) {
        int x = candidates.back();
        candidates.pop_back();
        if (!allowed(x,m)) continue;
        chosen[m] = x;
        update(x,1);
        search(m+1,size,candidates);
        update(x,-1);
    }
}

void init() {
    for (int z=1; z<625; ++z) {
        Vec x{};
        int a = z;
        for (int& u : x) { u=a%5; a/=5; }
        if (*std::find_if(x.begin(),x.end(),[](int r){return r!=0;})==1)
            points.push_back(x);
    }
    if (points.size()!=n) throw std::logic_error("point count");
    for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) {
        int t = 0;
        for (int k=0; k<4; ++k) t += points[i][k]*points[j][k];
        dot[i][j] = t%5;
        if (!dot[i][j]) planes[i].push_back(j);
    }
    for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) if (i!=j) {
        int k = 0;
        for (int h : planes[i]) if (!dot[j][h]) {
            if (k<2) normals[i][j][k] = h;
            ++k;
        }
        if (k!=6) throw std::logic_error("pencil size");
    }
    // Permutations on F_5^5 modulo the all-ones vector permute
    // the frame consisting of four basis points and (1,1,1,1).
    Row ids{0,1,2,3,4};
    do {
        std::array<int,n> perm;
        for (int j=0; j<n; ++j) {
            Row q{};
            for (int i=0; i<4; ++i) q[ids[i]]=points[j][i];
            Vec x;
            for (int i=0; i<4; ++i) x[i]=(5+q[i]-q[4])%5;
            int a = *std::find_if(x.begin(),x.end(),[](int v){return v;});
            for (int& v : x) v = v*inv[a]%5;
            perm[j] = index(x);
        }
        group.push_back(perm);
    } while (std::next_permutation(ids.begin(),ids.end()));
    Mask m;
    masks(m,0,0,false);
}
}

int main() {
    init();
    Set all;
    for (int i=0; i<n; ++i) all.push_back(i);
    for (int i=0; i<4; ++i) {
        Vec x{};
        x[i]=1;
        chosen[i]=index(x);
        update(chosen[i],1);
    }
    for (int t=0; t<=1; ++t) {
        chosen[4]=index({1,1,1,t});
        update(chosen[4],1);
        search(5,7,all);
        search(5,8,all);
        if (t) search(5,9,all);
        update(chosen[4],-1);
    }
    std::cout<<"seven, ranks three and four "<<rank7[3]<<' '<<rank7[4]<<'\n'
             <<"eight, total and singular "<<total8<<' '<<singular8<<'\n'
             <<"nine, initial ranks three to five "<<rank9[3]<<' '<<rank9[4]
             <<' '<<rank9[5]<<'\n';
    if (rank7[3]!=3837 || rank7[4]!=5523 || total8!=175976 || singular8!=47980 ||
        rank9[3]!=410 || rank9[4]!=599 || rank9[5]!=4195)
        throw std::logic_error("unexpected search count");
}
