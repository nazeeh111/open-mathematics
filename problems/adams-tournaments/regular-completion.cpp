// Exact extreme change for regular paired completions on thirteen vertices.
#include "tournament_canonical.hpp"
#include <atomic>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <set>
#include <thread>

using Rows=std::array<unsigned,11>;
struct Case { Rows g; int family; };
struct Record {
    int peak=std::numeric_limits<int>::min();
    Rows rows{};
    unsigned choices=0;
    std::uint64_t cases=0;
};

std::vector<Graph> nineBases(int minimum,int maximum) {
    std::vector<Graph> parents(1);
    for(int n=1;n<=9;++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        for(const auto& g:parents) for(unsigned s=0;s<(1u<<(n-1));++s) {
            auto h=g;
            h[n-1]=s;
            bool valid=true;
            for(int i=0;i<n;++i) {
                if(i<n-1 && !(s>>i&1)) h[i]|=1u<<(n-1);
                if(pop(h[i])>maximum || pop(h[i])+9-n<minimum)valid=false;
            }
            if(valid && seen.insert(canonical(h,n)).second)next.push_back(h);
        }
        parents=std::move(next);
    }
    return parents;
}

std::vector<Case> almostRegular() {
    std::vector<Case> result;
    for(const auto& h:nineBases(3,5)) {
        unsigned high=0,mid=0;
        for(int i=0;i<9;++i) {
            if(pop(h[i])==4)mid|=1u<<i;
            if(pop(h[i])==5)high|=1u<<i;
        }
        for(unsigned t=mid;;t=(t-1)&mid) {
            unsigned x=t|high,y=(mid^t)|high;
            int family=std::abs(pop(x)+1-5);
            if(family<=1) {
                Rows g{};
                for(int i=0;i<9;++i)g[i]=h[i]|((x>>i&1)?0:512)|((y>>i&1)?0:1024);
                g[9]=x|1024;g[10]=y;
                result.push_back({g,family});
            }
            if(!t)break;
        }
    }
    return result;
}

// Mark a minimum-key oriented pair of low vertices. Both endpoints have
// score 4 in the eleven-vertex base, so their masks have sizes 3 and 4.
int minimalMultiplicity(const Rows& g,unsigned low,unsigned high) {
    std::array<int,11> rank{};
    for(unsigned bits=low;bits;bits&=bits-1) {
        int v=__builtin_ctz(bits);
        rank[v]=12*pop(g[v]&low)+pop(g[v]&high);
    }
    const int key=144*rank[9]+rank[10];
    int ties=0;
    for(unsigned vs=low;vs;vs&=vs-1) {
        int v=__builtin_ctz(vs);
        for(unsigned ws=g[v]&low;ws;ws&=ws-1) {
            int w=__builtin_ctz(ws);
            int value=144*rank[v]+rank[w];
            if(value<key)return 0;
            if(value==key)++ties;
        }
    }
    return ties;
}

template<class Callback>
void twoLow(const Graph& h,int minFamily,int maxFamily,Callback consume) {
    std::array<unsigned,7> degree{};
    for(int i=0;i<9;++i)degree[pop(h[i])]|=1u<<i;
    unsigned optional=511u^(degree[2]|degree[6]);
    for(unsigned s=optional;;s=(s-1)&optional) {
        unsigned x=degree[6]|s;
        if(pop(x)==3) {
            unsigned mandatory=degree[6]|(degree[5]&~x);
            unsigned permitted=511u&~(degree[2]|(degree[3]&x));
            unsigned free=permitted^mandatory;
            for(unsigned t=free;;t=(t-1)&free) {
                unsigned y=mandatory|t;
                if(pop(y)==4) {
                    unsigned low=1536u|degree[2]|(degree[3]&(x^y))|(degree[4]&x&y);
                    unsigned high=degree[6]|(degree[5]&(x^y))|(degree[4]&~(x|y));
                    int family=pop(high);
                    if(family>=minFamily && family<=maxFamily) {
                        Rows g{};
                        for(int i=0;i<9;++i)g[i]=h[i]|((x>>i&1)?0:512)|((y>>i&1)?0:1024);
                        g[9]=x|1024; g[10]=y;
                        int multiplicity=minimalMultiplicity(g,low,high);
                        if(multiplicity)consume(g,family,multiplicity);
                    }
                }
                if(!t)break;
            }
        }
        if(!s)break;
    }
}

// The two channels count paths with endpoint weights 2m at their start
// and 2(1-m) at their end respectively, the second on reversed paths.
int maximum(const Rows& g,unsigned& selected) {
    constexpr unsigned all=2047;
    std::array<unsigned,11> in;
    std::array<int,11> m{},totals{};
    std::array<std::array<int,2>,2048*11> state;
    for(int i=0;i<11;++i) {
        in[i]=all^(g[i]|(1u<<i));
        m[i]=pop(g[i])-4;
    }
    for(unsigned s=1;s<=all;++s) for(unsigned b=s;b;b&=b-1) {
        int i=__builtin_ctz(b);
        unsigned rest=s^(1u<<i);
        auto& a=state[s*11+i];
        a=rest?std::array<int,2>{0,0}:std::array<int,2>{m[i],2-m[i]};
        auto* prev=&state[rest*11];
        for(unsigned p=rest&in[i];p;p&=p-1)a[0]+=prev[__builtin_ctz(p)][0];
        for(unsigned p=rest&g[i];p;p&=p-1)a[1]+=prev[__builtin_ctz(p)][1];
        totals[i]+=a[0]+a[1];
    }
    std::vector<std::pair<int,int>> candidates;
    for(int i=0;i<11;++i)if(m[i]==1)candidates.emplace_back(totals[i],i);
    std::sort(candidates.rbegin(),candidates.rend());
    int twice=0;
    selected=0;
    for(std::size_t j=0;j<candidates.size();++j) {
        auto [weight,i]=candidates[j];
        if(j<candidates.size()/2){twice+=weight;selected|=1u<<i;}
        else twice-=weight;
    }
    if(twice%2)std::abort();
    return twice/2;
}

#ifndef REGULAR_COMPLETION_LIBRARY
int main(int argc,char**argv) {
    int workers=argc>1?std::atoi(argv[1]):4;
    if(workers<1||workers>32)return 2;
    int minFamily=argc>2?std::atoi(argv[2]):0;
    int maxFamily=argc>3?std::atoi(argv[3]):5;
    if(minFamily<0 || minFamily>maxFamily || maxFamily>5)return 2;
    std::vector<Case> graphs;
    std::vector<Graph> bases;
    if(minFamily<=1)graphs=almostRegular();
    if(maxFamily>=2)bases=nineBases(minFamily==2 && maxFamily==2?3:2,6);
    std::atomic<std::size_t> next{0};
    std::vector<std::array<Record,6>> partial(workers);
    std::vector<std::thread> pool;
    for(int w=0;w<workers;++w)pool.emplace_back([&,w]{
        auto record=[&](const Rows& g,int family,int=1) {
            auto& r=partial[w][family];
            unsigned shortcut=0;int change=maximum(g,shortcut);++r.cases;
            if(change>r.peak || (change==r.peak && g<r.rows)) {
                r.peak=change;r.rows=g;r.choices=shortcut;
            }
        };
        for(;;) {
            auto i=next.fetch_add(1);
            if(i<graphs.size()) {
                const auto& c=graphs[i];
                if(c.family>=minFamily && c.family<=maxFamily)record(c.g,c.family);
            } else if(i<graphs.size()+bases.size())
                twoLow(bases[i-graphs.size()],std::max(2,minFamily),maxFamily,record);
            else break;
        }
    });
    for(auto& t:pool)t.join();
    for(int family=minFamily;family<=maxFamily;++family) {
        Record best;
        std::uint64_t cases=0;
        for(auto& local:partial) {
            auto& r=local[family];cases+=r.cases;
            if(r.peak>best.peak || (r.peak==best.peak && r.rows<best.rows))best=r;
        }
        std::cout<<"exception_pairs "<<family<<" base_encodings "<<cases<<" peak_change "<<best.peak
                 <<" shortcut_mask "<<best.choices<<" rows";
        for(auto row:best.rows)std::cout<<' '<<row;
        std::cout<<std::endl;
    }
}

#endif
