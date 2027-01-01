// Ordered path lists in a Paley tournament. Only one boundary in a
// list may have a condition. Run with 7 or 19 as the argument.
// Compile with c++ -O3 -std=c++17 and retain assertions.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Mask = unsigned;
using Count = uint64_t;
constexpr int width = 22;  // 1+4+7+10
using Vector = array<Count,width>;
constexpr int row[] = {0,0,1,5,12};
int pop(Mask x) { return __builtin_popcount(x); }
int first(Mask x) { return __builtin_ctz(x); }
Mask bit(int j) { return 1u<<j; }

// With a paths the column index within its row is 0 for no condition.
// Boundary i (between slots i and i+1, i=1,...,a-1) gives indices
// 3*i-2 for next in S, 3*i-1 for last outside S, 3*i for both.
void countLists(int p,int root,Mask S) {
    vector<vector<Mask>> layer(p);
    vector<int> offset(bit(p));
    for (Mask s=0;s<bit(p);++s) if (!(s&bit(root))) {
        int t=pop(s);
        offset[s]=int(layer[t].size())*t;
        layer[t].push_back(s);
    }
    vector<Vector> prev(1);
    prev[0][0]=1;
    // sums[endpoint][number of vertices][column]
    Vector sums[19][20]{};
    sums[root][1][0]=1;
    for (int t=1;t<p;++t) {
        vector<Vector> curr(t*layer[t].size());
        int lim=t>=4 ? width : row[t+1];
        for (Mask s: layer[t]) {
            int slot=offset[s];
            for (Mask e=s;e;e&=e-1) {
                int j=first(e);
                Vector& dst=curr[slot++];
                Mask f=s^bit(j);
                int k=offset[f];
                for (Mask a=f ? f : bit(root);a;a&=a-1) {
                    int i=first(a);
                    const auto& src=prev[k++];
                    if (S&bit((p+j-i)%p)) {
                        for (int h=0;h<lim;h++) dst[h]+=src[h];
                    }
                    for (int l=1;l<=3 && l<=t;++l) {
                        int end=row[l+1];
                        for (int h=row[l];h<end;h++) dst[end+h-row[l]]+=src[h];
                        // A new test is imposed only if no earlier one is active.
                        auto mass=src[row[l]];
                        int pos=end+3*l-2;
                        if (S&bit(j)) dst[pos]+=mass;
                        if (!(S&bit(i))) {
                            dst[pos+1]+=mass;
                            if (S&bit(j)) dst[pos+2]+=mass;
                        }
                    }
                }
                for (int h=0;h<width;h++) sums[j][t+1][h]+=dst[h];
            }
        }
        prev.swap(curr);
    }
    for (int j=0;j<p;++j) for(int l=1;l<=4;l++)
        for(int h=0;h<=3*(l-1);h++) {
            cout<<root<<' '<<j<<' '<<l<<' '<<h;
            for (int t=1;t<=p;t++) cout<<' '<<sums[j][t][row[l]+h];
            cout<<'\n';
        }
    cout<<flush;
}
int main(int argc,char **argv) {
    assert(argc==2);
    int p=stoi(argv[1]);
    assert(p==7 || p==19);
    Mask S=0;
    for(int i=1;i<p;i++) S|=bit(i*i%p);
    for(int root : {0,1,p-1}) countLists(p,root,S);
}
