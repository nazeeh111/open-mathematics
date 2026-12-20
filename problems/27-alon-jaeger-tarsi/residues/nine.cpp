// Linear tests on eight projective columns and a ninth point. Adapted from pivots/four.cpp.
// Compile with c++ -O3 -std=c++17 nine.cpp -o nine
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int n = 156;
using Vec = std::array<int, 4>;
using Set = std::vector<int>;
std::vector<Vec> points;
std::array<Set,n> planes;
std::array<std::array<int,n>,n> dot;
std::array<std::array<std::array<int,2>,n>,n> normals;
std::array<int,n> count{};
std::array<int,8> chosen;
long long cases, singular, surviving, second, final;

int index(Vec x) {
    auto pos = std::find(points.begin(),points.end(),x);
    if (pos == points.end()) throw std::logic_error("missing point");
    return int(pos-points.begin());
}
void update(int x, int sign) {
    for (int h : planes[x]) count[h]+=sign;
}
// No fifth point on a plane, or third on a line.
bool allowed(int x, int m) {
    for (int h : planes[x]) if (count[h]>=4) return false;
    for (int i=0;i<m;i++) for (int j=0;j<i;j++) {
        auto h = normals[chosen[i]][chosen[j]];
        if (!dot[x][h[0]] && !dot[x][h[1]]) return false;
    }
    return true;
}
void test() {
    ++cases;
    // Sum P(y)^2 and P(y)^2 y / L_i(y) over projective y at which
    // P(y) is nonzero. Here P is the product of the eight forms.
    constexpr int inv[] = {0,1,3,2,4};
    int total=0;
    std::array<Vec,8> row{};
    for (int y=0;y<n;y++) {
        int p=1;
        for (int v : chosen) {
            p=p*dot[y][v]%5;
            if (!p) break;
        }
        if (!p) continue;
        total+=p*p;
        for (int i=0;i<8;i++) {
            int a=p*p*inv[dot[y][chosen[i]]]%5;
            for (int j=0;j<4;j++) row[i][j]+=a*points[y][j];
        }
    }
    if (total%5) return;
    ++singular;
    int bad=0;
    for (int x=0;x<n;x++) {
        bool kernel=true;
        for (Vec r : row) {
            int a=0;
            for (int j=0;j<4;j++) a+=points[x][j]*r[j];
            if (a%5) { kernel=false; break; }
        }
        // Try inserting the ninth column twice, also removing a whole square.
        if (kernel && allowed(x,8)) {
            ++bad;
            bool fail=true;
            for(int i=0;i<8 && fail;i++) for(int j=0;j<=i && fail;j++) {
                int sum=0;
                for(int y=0;y<n;y++) {
                    int t=dot[y][x]*dot[y][x]%5;
                    for(int u=0;u<8 && t;u++){
                        if(u!=i) t=t*dot[y][chosen[u]]%5;
                        if(u!=j) t=t*dot[y][chosen[u]]%5;
                    }
                    sum+=t;
                }
                if(sum%5) fail=false;
            }
            if(fail) ++final;
        }
    }
    surviving+=bad;
    if (bad>1) ++second;
}
void search(int m, Set candidates) {
    if (m==8) {test(); return;}
    while (int(candidates.size())>=8-m) {
        int x=candidates.back();
        candidates.pop_back();
        if (!allowed(x,m)) continue;
        chosen[m]=x;
        update(x,1); search(m+1,candidates); update(x,-1);
    }
}
}
int main() {
    for (int z=1;z<625;z++) {
        Vec x{};
        int a=z;
        for (int& u : x) {u=a%5; a/=5;}
        if (*std::find_if(x.begin(),x.end(),[](int r){return r!=0;})==1)
            points.push_back(x);
    }
    if (points.size()!=n) throw std::logic_error("point count");
    for (int i=0;i<n;i++) for (int j=0;j<n;j++) {
        int t=0;
        for (int k=0;k<4;k++) t+=points[i][k]*points[j][k];
        dot[i][j]=t%5;
        if (t%5==0) planes[i].push_back(j);
    }
    for (int i=0;i<n;i++) for (int j=0;j<n;j++) if (i!=j) {
        int k=0;
        for (int h : planes[i]) if (!dot[j][h]) {
            if (k<2) normals[i][j][k]=h;
            ++k;
        }
        if (k!=6) throw std::logic_error("pencil size");
    }
    Set all;
    for (int i=0;i<n;i++) all.push_back(i);
    for (int i=0;i<4;i++) {
        Vec x{}; x[i]=1;
        chosen[i]=index(x);
        update(chosen[i],1);
    }
    for (int t=0;t<=1;t++) {
        chosen[4]=index({1,1,1,t});
        update(chosen[4],1); search(5,all); update(chosen[4],-1);
    }
    std::cout<<"configurations "<<cases<<", zero square coefficient "<<singular
             <<", exceptional points "<<surviving<<", multiple "<<second<<", full failures "<<final<<"\n";
    if (cases!=175976 || singular!=47980 || surviving!=732 || second || final)
        throw std::logic_error("four-check result");
}
