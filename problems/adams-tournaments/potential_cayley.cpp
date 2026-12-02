// Cayley tournaments of the nonabelian group of order 21.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using Mask=std::uint32_t;
using Count=std::int64_t;
constexpr int n=21;

int mul(int v,int w) {
    int i=v%7, j=v/7, k=w%7, l=w/7;
    return (i+(1<<j)*k)%7+7*((j+l)%3);
}
int inverse(int v) {
    for(int w=0;w<n;++w) if(!mul(v,w)) return w;
    std::abort();
}
int automorphism(int v,int r,int a) {
    int i=v%7, j=v/7;
    return (r*i+((1<<j)-1)*a)%7+7*j;
}
std::array<Count,n> paths(Mask steps) {
    std::array<Mask,n> incoming{};
    for(int u=1;u<n;++u)
        for(int v=1;v<n;++v) if(steps&(1u<<mul(inverse(u),v)))
            incoming[v]|=1u<<(u-1);
    const Mask limit=1u<<(n-1);
    std::vector<Count> dp(static_cast<size_t>(limit)*(n-1));
    std::array<Count,n> sums{};
    for(Mask S=1;S<limit;++S) for(Mask end=S;end;end&=end-1) {
        int j=__builtin_ctz(end), v=j+1;
        Mask prev=S^(1u<<j);
        Count value=(!prev && (steps&(1u<<v)));
        for(Mask pred=prev&incoming[v];pred;pred&=pred-1)
            value+=dp[static_cast<size_t>(prev)*(n-1)+__builtin_ctz(pred)];
        dp[static_cast<size_t>(S)*(n-1)+j]=value;
        sums[v]+=value;
    }
    return sums;
}
int main() {
    std::vector<int> reps;
    for(int g=1;g<n;++g) if(g<inverse(g)) reps.push_back(g);
    unsigned types=0,candidates=0,weakOrbits=0,weakModels=0;
    Count maxmin=std::numeric_limits<Count>::min();
    Count maxmax=maxmin;
    for(Mask code=0; code<(1u<<reps.size());++code) {
        Mask steps=0;
        for(unsigned i=0;i<reps.size();++i)
            steps|=1u<<((code&(1u<<i))?inverse(reps[i]):reps[i]);
        bool canonical=true;
        for(int r=1;r<7 && canonical;++r) for(int a=0;a<7 && canonical;++a) {
            Mask image=0;
            for(Mask bits=steps;bits;bits&=bits-1)
                image|=1u<<automorphism(__builtin_ctz(bits),r,a);
            canonical=image>=steps;
        }
        if(!canonical) continue;
        ++types;
        auto p=paths(steps);
        Count worst=std::numeric_limits<Count>::max(),best=std::numeric_limits<Count>::min();
        for(Mask bits=steps;bits;bits&=bits-1) {
            int d=__builtin_ctz(bits);
            Count change=p[d]-1-p[inverse(d)];
            worst=std::min(worst,change);
            best=std::max(best,change);
            if(change>=0) {
                ++weakOrbits;
                std::cout<<"weak "<<steps<<' '<<d<<' '<<change<<std::endl;
            }
        }
        weakModels+=best>=0;
        candidates+=worst>=0;
        maxmin=std::max(maxmin,worst);
        maxmax=std::max(maxmax,best);
    }
    std::cout<<"step_sets automorphism_orbits candidates weak_models weak_steps max_min_delta max_max_delta\n"
             <<(1u<<reps.size())<<' '<<types<<' '<<candidates<<' '<<weakModels<<' '
             <<weakOrbits<<' '<<maxmin<<' '<<maxmax<<std::endl;
}
