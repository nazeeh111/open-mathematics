// Floating-point discovery of sparse Rayleigh witnesses only.
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <algorithm>

static constexpr int maxm=20;
static constexpr int maxn=2*maxm-1;

struct State {
    int m;
    double gram[maxn], threshold;
    int ix[maxn];
    double chol[maxm][maxm];

    bool push(int i) {
        double w=gram[0]-threshold;
        for (int j=0; j<i; ++j) {
            double v=gram[std::abs(ix[i]-ix[j])];
            for(int b=0;b<j;b++) v-=chol[i][b]*chol[j][b];
            chol[i][j]=v*chol[j][j];
            w-=chol[i][j]*chol[i][j];
        }
        if (!(w>0)) return false;
        chol[i][i]=1/std::sqrt(w);
        return true;
    }

    std::uint64_t run(std::uint64_t seed, int tries) {
        int n=2*m-1;
        std::mt19937_64 rng(seed);
        for(int i=0;i<n;i++)ix[i]=i;
        auto mask=[&]() {
            std::uint64_t b=0;
            for(int i=0;i<m;i++)b|=(std::uint64_t(1)<<ix[i]);
            return b;
        };
        for(int trial=0;trial<tries;trial++) {
            for(int i=0;i<m-1;i++) {
                std::swap(ix[i],ix[i+int(rng()%(n-i))]);
                if (!push(i))return mask();
            }
            for(int j=m-1;j<n;j++){
                std::swap(ix[m-1],ix[j]);
                if (!push(m-1))return mask();
            }
        }
        return 0;
    }
};
int main() {
    int tries;
    std::uint64_t seed;
    State s{};
    while(std::cin>>s.m>>s.threshold>>seed>>tries) {
        if(s.m<2||s.m>maxm||tries<=0||!(s.threshold>0))return 2;
        for(int i=0;i<2*s.m-1;i++)
            if(!(std::cin>>s.gram[i])||!std::isfinite(s.gram[i]))return 2;
        std::cout<<s.run(seed,tries)<<std::endl;
    }
    return std::cin.eof()?0:1;
}
