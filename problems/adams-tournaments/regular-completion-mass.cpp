// Labeled mass audit for the canonical two-low-vertex extension.
#define REGULAR_COMPLETION_LIBRARY
#include "regular-completion.cpp"
#include <map>

using Number=std::uint64_t;
Number factorial(int n) {
    Number answer=1;
    for(int j=2;j<=n;++j)answer*=j;
    return answer;
}

// Remove vertex zero and specify its out-neighbor set. Sorting the
// remaining degree list exploits relabeling while preserving counts.
Number labeled(std::vector<int> scores,std::map<std::vector<int>,Number>& memo) {
    if(scores.empty())return 1;
    std::sort(scores.begin(),scores.end());
    int n=scores.size(),d=scores.front();
    if(d<0 || scores.back()>=n)return 0;
    if(auto j=memo.find(scores);j!=memo.end())return j->second;
    Number sum=0;
    for(unsigned mask=0;mask<(1u<<(n-1));++mask) {
        if(pop(mask)!=d)continue;
        std::vector<int> rest(scores.begin()+1,scores.end());
        for(int j=0;j<n-1;++j)if(!(mask>>j&1))--rest[j];
        sum+=labeled(rest,memo);
    }
    return memo.emplace(scores,sum).first->second;
}

unsigned automorphisms(const Graph& h) {
    std::array<int,9> image{};
    auto visit=[&](auto&& self,int u,unsigned unused)->unsigned {
        if(!unused)return 1;
        unsigned total=0;
        for(unsigned rest=unused;rest;rest&=rest-1) {
            int v=__builtin_ctz(rest);
            if(pop(h[u])!=pop(h[v]))continue;
            bool ok=true;
            for(int i=0;i<u;++i)
                if((h[u]>>i&1)!=(h[v]>>image[i]&1)){ok=false;break;}
            if(ok){image[u]=v;total+=self(self,u+1,unused^(1u<<v));}
        }
        return total;
    };
    return visit(visit,0,511);
}

int main() {
    std::array<Number,6> total{},cases{};
    // Every tie multiplicity is at most choose(5,2)=10 in bins 2..5.
    constexpr Number denominator=2520;
    for(const auto& h:nineBases(3,5)) {
        unsigned high=0,mid=0;
        for(int v=0;v<9;++v) {
            if(pop(h[v])==4)mid|=1u<<v;
            if(pop(h[v])==5)high|=1u<<v;
        }
        auto orbit=factorial(9)/automorphisms(h);
        for(unsigned s=mid;;s=(s-1)&mid) {
            int family=std::abs(pop(s|high)+1-5);
            if(family<=1) {
                // 55 pair marks of a regular R, one exceptional pair for k=1.
                total[family]+=(family?110:2)*orbit*denominator;
                ++cases[family];
            }
            if(!s)break;
        }
    }
    for(const auto& h:nineBases(2,6)) {
        auto orbit=factorial(9)/automorphisms(h);
        twoLow(h,2,5,[&](const Rows&,int k,int multiplicity) {
            if(denominator%multiplicity)std::abort();
            total[k]+=110*orbit*(denominator/multiplicity);
            ++cases[k];
        });
    }
    std::map<std::vector<int>,Number> memo;
    for(int k=0;k<=5;++k) {
        std::vector<int> scores(k,4);
        scores.insert(scores.end(),11-2*k,5);
        scores.insert(scores.end(),k,6);
        auto fixed=labeled(scores,memo);
        auto assignments=factorial(11)/(factorial(11-2*k)*factorial(k)*factorial(k));
        auto expected=fixed*assignments;
        if(total[k]!=expected*denominator) return 1;
        std::cout<<"k "<<k<<" fixed_scores "<<fixed<<" all_labels "<<expected
                 <<" checked_encodings "<<cases[k]<<std::endl;
    }
}
