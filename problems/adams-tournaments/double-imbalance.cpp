// c++ -O3 -std=c++17 double-imbalance.cpp -o imbalance && ./imbalance 8 4
#include "tournament_canonical.hpp"
#include <atomic>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <set>
#include <thread>
using Rows=std::array<unsigned,17>;
using Count=std::int64_t;
using Profile=std::array<std::array<Count,17>,17>;

Rows doubled(const Graph& g,int n) {
    Rows r{};
    for(int i=0;i<n;++i) {
        r[2*i]|=1u<<(2*i+1);
        r[2*i+1]|=1u<<(2*n);
        r[2*n]|=1u<<(2*i);
        for(int j=0;j<n;++j) if(i!=j)
            for(int a=0;a<2;++a) r[2*i+a]|=1u<<(2*j+(a^!(g[i]>>j&1)));
    }
    return r;
}

void addEnds(const Rows& g,int n,Profile& total,std::vector<Count>& dp) {
    const unsigned limit=1u<<n;
    for(unsigned s=1;s<limit;++s) {
        auto& row=total[pop(s)-1];
        for(unsigned b=s;b;b&=b-1) {
            int j=__builtin_ctz(b);
            unsigned rest=s^(1u<<j);
            Count sum=!rest;
            const Count* smaller=&dp[rest*n];
            for(unsigned pred=rest&~g[j];pred;pred&=pred-1)
                sum+=smaller[__builtin_ctz(pred)];
            dp[s*n+j]=sum;row[j]+=sum;
        }
    }
}

struct Result {
    Count gap=std::numeric_limits<Count>::max();
    Count numerator=0,denominator=1;
    std::size_t best=0;
    int firstUnequal=100;
};

int main(int argc,char**argv) {
    int limit=argc>1?std::atoi(argv[1]):7;
    int workers=argc>2?std::atoi(argv[2]):1;
    if(limit<1 || limit>8 || workers<1 || workers>16)return 2;
    std::vector<Graph> bases(1);
    std::cout<<"order types first_unequal_path_length max_ratio_numerator denominator min_total_gap max_ratio_rows\n";
    for(int n=1;n<=limit;++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        for(const auto& g:bases)for(unsigned s=0;s<(1u<<(n-1));++s) {
            auto h=g;h[n-1]=s;
            for(int i=0;i<n-1;++i)if(!(s>>i&1))h[i]|=1u<<(n-1);
            if(seen.insert(canonical(h,n)).second)next.push_back(h);
        }
        bases=std::move(next);
        std::vector<Result> results(bases.size());
        std::atomic<std::size_t> cursor{0};
        auto scan=[&](){
            int N=2*n+1;
            std::vector<Count> dp((1u<<N)*N);
            for(;;) {
                auto index=cursor.fetch_add(1);
                if(index>=bases.size())break;
                auto g=doubled(bases[index],n);
                Profile sums{};
                addEnds(g,N,sums,dp);
                for(int i=0;i<N;++i)g[i]^=((1u<<N)-1)^(1u<<i);
                addEnds(g,N,sums,dp);
                auto& result=results[index];
                std::array<Count,17> h{};
                for(int k=0;k<N;++k) {
                    for(int i=0;i<N;++i)h[i]+=sums[k][i];
                    Count imbalance=0;
                    for(int i=0;i<n;++i)
                        imbalance+=std::llabs(sums[k][2*i]-sums[k][2*i+1]);
                    if(imbalance)result.firstUnequal=std::min(result.firstUnequal,k);
                    if(imbalance>=sums[k][2*n]) {
                        std::cerr<<"lengthwise failure at order "<<n<<" length "<<k<<" masks";
                        for(int i=0;i<n;++i)std::cerr<<' '<<bases[index][i];
                        std::cerr<<std::endl;std::exit(1);
                    }
                }
                for(int i=0;i<n;++i)
                    result.numerator+=std::llabs(h[2*i]-h[2*i+1]);
                result.denominator=h[N-1];
                result.gap=result.denominator-result.numerator;
            }
        };
        std::vector<std::thread> pool;
        for(int w=0;w<workers;++w)pool.emplace_back(scan);
        for(auto& w:pool)w.join();
        Result best;
        for(std::size_t i=0;i<results.size();++i) {
            const auto& a=results[i];
            if(i==0 || (__int128)a.numerator*best.denominator>(__int128)best.numerator*a.denominator) {
                best.numerator=a.numerator;best.denominator=a.denominator;best.best=i;
            }
            best.gap=std::min(best.gap,a.gap);
            best.firstUnequal=std::min(best.firstUnequal,a.firstUnequal);
        }
        std::cout<<n<<' '<<bases.size()<<' '<<(best.firstUnequal==100?-1:best.firstUnequal)
                 <<' '<<best.numerator<<' '<<best.denominator<<' '<<best.gap;
        for(int i=0;i<n;++i)std::cout<<' '<<bases[best.best][i];
        std::cout<<std::endl;
    }
}
