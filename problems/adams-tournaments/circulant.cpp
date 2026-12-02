// Exact enumeration of cyclic Cayley tournaments through order 19.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Mask = unsigned;
using Count = std::int64_t;

Mask bit(int v) { return 1u << v; }

std::vector<Count> paths(int n, Mask steps) {
    // Mask S stores vertices 1,...,n-1 reached after leaving 0.
    const Mask end = bit(n-1);
    std::vector<Count> dp(static_cast<size_t>(end)*(n-1)), totals(n*n);
    std::vector<Mask> incoming(n);
    for (int v=1; v<n; ++v)
        for (int u=1; u<n; ++u)
            if (steps & bit((v-u+n)%n)) incoming[v] |= bit(u-1);
    for (Mask S=1; S<end; ++S) {
        for (Mask vertices=S; vertices; vertices &= vertices-1) {
            const int j=__builtin_ctz(vertices), v=j+1;
            const Mask rest=S^bit(j);
            Count count=(rest==0 && (steps & bit(v)));
            for (Mask pred=rest & incoming[v]; pred; pred &= pred-1)
                count += dp[static_cast<size_t>(rest)*(n-1)+__builtin_ctz(pred)];
            dp[static_cast<size_t>(S)*(n-1)+j]=count;
            totals[v*n+__builtin_popcount(S)]+=count;
        }
    }
    return totals;
}

int main(int argc, char** argv) {
    int limit=argc==2 ? std::atoi(argv[1]) : 15;
    if(limit<3 || limit>19 || !(limit%2)) return 2;
    std::cout << "order step_sets unit_orbits candidates max_min_delta strictly_all_lengths\n";
    for(int n=3; n<=limit; n+=2) {
        int m=n/2, reps=0, candidates=0, strict=0;
        Count best=INT64_MIN;
        for(Mask code=0; code<bit(m); ++code) {
            Mask steps=0;
            for(int d=1; d<=m; ++d) steps |= bit((code & bit(d-1)) ? n-d : d);
            bool minimal=true;
            for(int k=2; k<n && minimal; ++k) {
                if(std::gcd(k,n)!=1) continue;
                Mask scaled=0;
                for(int d=1; d<n; ++d) if(steps & bit(d)) scaled |= bit((k*d)%n);
                minimal=scaled>=steps;
            }
            if(!minimal) continue;
            ++reps;
            auto p=paths(n,steps);
            Count worst=INT64_MAX;
            bool strictWitness=false;
            for(int d=1; d<n; ++d) if(steps & bit(d)) {
                Count total=0;
                bool decreasesEveryLength=true;
                for(int k=2;k<n;++k) {
                    Count delta=p[d*n+k]-p[(n-d)*n+k];
                    total+=delta;
                    decreasesEveryLength &= delta<0;
                }
                worst=std::min(worst,total);
                strictWitness |= decreasesEveryLength;
            }
            strict+=strictWitness;
            best=std::max(best,worst);
            if(worst>=0) {
                ++candidates;
                std::cout << "candidate order=" << n << " steps_mask=" << steps << " paths=";
                for (auto x:p) std::cout << ' ' << x;
                std::cout << '\n';
            }
        }
        std::cout << n << ' ' << bit(m) << ' ' << reps << ' ' << candidates << ' ' << best << ' ' << strict << std::endl;
    }
}
