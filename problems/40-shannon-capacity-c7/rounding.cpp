// Balanced rounding of the 382-element orbit. No external input.
// Compile with c++ -std=c++20 -O3 rounding.cpp -o rounding
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
using Five = array<int,5>;
using Bits = uint64_t;
constexpr int n=382;
constexpr Five s{7,49,343,2401,763}; // 7^(i+1) modulo 7n
constexpr Five inverse_s{273,39,333,375,381}; // modulo n
constexpr int mod(int v) { return (v%n+n)%n; }
void check(bool test) {
    if (!test) throw runtime_error("failed check");
}
int digit(int i, int v, int phase) {
    return (s[i]*v+phase)/n%7;
}
bool close(const Five &h, int v, int w) {
    for (int i=0;i<5;i++) {
        int d=abs(digit(i,v,h[i])-digit(i,w,h[i]));
        if (2<=d && d<=5) return false;
    }
    return true;
}

// L(r) can be used in a local matching if it is a conflict and
// neither endpoint lies in the indicated pair of other windows.
int count_local(int p, int q) {
    int mask=0;
    for (int r=0;r<8;r++)
        if (mod(p+109*r+8)>=124 && mod(q+49*r+8)>=26)
            mask |= 1<<r;
    bool spare=mod(p+8)>=16 && mod(p-109+8)>=16 &&
               mod(q+8)>=16 && mod(q-49+8)>=16;
    return popcount(unsigned(mask)) + int(spare && (mask&129)==0);
}
unsigned char local[n][n];

struct Edge { int a,b; };
struct Matching {
    array<Edge,45> edges;
    array<Bits,n> incident{};
    int size=0;
    void add(int a, int b) {
        check(a!=b && size<45);
        edges[size]={a,b};
        incident[a] |= Bits(1)<<size;
        incident[b] |= Bits(1)<<size;
        ++size;
    }
    // It suffices to find 20 disjoint edges. Try an edge at a leaf
    // first. If no leaf exists, minimize the sum of the two degrees.
    int construct(const Five &h) {
        Bits active=(Bits(1)<<size)-1;
        int picked=0;
        array<bool,n> used{};
        while (active && picked<20) {
            int choice=-1,least=100;
            for (Bits m=active;m;m&=m-1) {
                int i=countr_zero(m);
                auto [a,b]=edges[i];
                int x=popcount(incident[a]&active);
                int y=popcount(incident[b]&active);
                if (x==1 || y==1) { choice=i; break; }
                if (x+y<least) { least=x+y; choice=i; }
            }
            check(choice>=0);
            auto [a,b]=edges[choice];
            check(!used[a] && !used[b] && close(h,a,b));
            used[a]=used[b]=true;
            ++picked;
            active &= ~(incident[a] | incident[b]);
        }
        return picked;
    }
};

int witness(const Five &h) {
    Matching g;
    for (int i=0;i<5;i++) {
        auto label=[&](int r){return mod((r-h[i])*inverse_s[i]);};
        g.add(label(0),label(-1));
        for (int r=0;r<8;r++) {
            int v=label(r),w=label(r-8);
            if (close(h,v,w)) g.add(v,w);
        }
    }
    return g.construct(h);
}

void lower() {
    const Five h{0,14,83,220,379};
    const int omitted[]={0,1,3,4,12,26,31,33,55,61,70,149,164,198,218,296,327,335,373,380};
    vector<int> left;
    for (int i=0;i<n;i++)
        if (find(begin(omitted),end(omitted),i)==end(omitted)) left.push_back(i);
    check(left.size()==362);
    for (int v:left) for (int w:left) if (v<w) check(!close(h,v,w));
    cout<<"Separated labels: "<<left.size()<<endl;
}

void original() {
    const Five t{40,123,40,123,40};
    const Five h{283,864,283,864,283};
    for (int v=0;v<n;v++) for (int i=0;i<5;i++)
        check(digit(i,v,h[i])==2*mod(s[i]/7*v+t[i])/109);
    constexpr array<int,25> a{15,17,37,68,69,76,115,124,154,203,252,263,276,277,278,281,283,287,288,290,297,325,360,372,374};
    constexpr array<int,25> b{123,27,107,342,177,146,125,232,164,213,262,193,284,285,286,289,291,13,14,346,353,269,304,302,318};
    array<bool,n> removed{},used{};
    for (size_t j=0;j<a.size();j++) {
        int v=a[j],w=b[j];
        check(v!=w && !used.at(v) && !used.at(w) && close(h,v,w));
        removed[v]=used[v]=used[w]=true;
    }
    int pairs=0;
    for (int v=0;v<n;v++) if (!removed[v])
        for (int w=0;w<v;w++) if (!removed[w]) {
            check(!close(h,v,w));
            ++pairs;
        }
    check(pairs==357*356/2);
    cout<<"Original image: 25 disjoint conflicts and 357 separated labels."<<endl;
}

int main() {
    lower();
    original();
    for (int i=0;i<5;i++) check(mod(s[i]*inverse_s[i])==1);
    int pairs=0;
    for (int p=0;p<n;p++) for (int q=0;q<n;q++) {
        int m=count_local(p,q);
        check(3<=m && m<=8);
        local[p][q]=m;
        pairs+=m==3;
    }
    cout<<"Pairs with three local edges: "<<pairs<<endl;
    array<long long,20> counts{};
    for (int h4=0;h4<n;h4++) for (int h2=0;h2<n;h2++) {
        if (local[h4][h2]!=3) continue;
        for (int h1=0;h1<n;h1++) {
            int p1=mod(n-1-109*h1);
            int p2=mod(n-1-h1-109*h2),q2=mod(h4-49*h2);
            int q4=mod(n-1-h1-49*h4);
            int partial=3+local[p2][q2];
            for (int h3=0;h3<n;h3++) {
                int q1=mod(h3-49*h1);
                int p3=mod(n-1-h2-109*h3),q3=mod(n-1-49*h3);
                int p4=mod(n-1-h3-109*h4);
                int lower=partial+local[p1][q1]+local[p3][q3]+local[p4][q4];
                if (lower>=20) continue;
                ++counts[lower];
                Five h{0,h1,h2,h3,h4};
                if (witness(h)<20) {
                    cerr<<"Unresolved "<<h1<<" "<<h2<<" "<<h3<<" "<<h4<<endl;
                    return 1;
                }
            }
        }
    }
    for (int k=15;k<20;k++) cout<<k<<" "<<counts[k]<<endl;
    cout<<"Every remaining phase has 20 disjoint confusable pairs."<<endl;
}
