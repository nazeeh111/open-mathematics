// Deterministic sampled search. Compile with C++17 and run without arguments.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>

int n;
int p[12][12][13];
unsigned out[12];

void paths(int s, int v, unsigned used, int length) {
    for(unsigned options=out[v]&~used; options; options &= options-1) {
        int w=__builtin_ctz(options);
        ++p[s][w][length+1];
        paths(s,w,used|(1u<<w),length+1);
    }
}

int main() {
    std::mt19937 rng(275);
    for(n=5; n<=10; ++n) {
      int descending=0;
      for (int trial=0; trial<20000; ++trial) {
        for(auto &row:p) for(auto &pair:row) std::fill_n(pair,13,0);
        std::fill_n(out,n,0);
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
            if(rng()&1) out[i]|=1u<<j; else out[j]|=1u<<i;
        }
        for(int i=0;i<n;++i) paths(i,i,1u<<i,0);
        bool eligible=true, descent=false;
        for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(out[i]&(1u<<j)) {
            bool gain=false, loss=false;
            int total=0;
            for(int k=2;k<n;++k) {
                int d=p[i][j][k]-p[j][i][k];
                total+=d;
                gain |= d>0; loss |= d<0;
            }
            eligible &= gain || !loss;
            descent |= total<0;
        }
        descending+=descent;
        if(eligible && descent) {
            std::cout << "n=" << n << " trial=" << trial << " rows:";
            for(int i=0;i<n;++i) std::cout << ' ' << out[i];
            std::cout << '\n';
            return 0;
        }
    }
    std::cout << n << " sampled=20000 with_total_descent=" << descending << std::endl;
    }
}
