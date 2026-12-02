// Odd-order quotient tournaments admitting positive integer balancing weights.
#include "tournament_canonical.hpp"
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
int pf(const Graph& g,unsigned mask){
    if(!mask)return 1;
    int i=__builtin_ctz(mask);unsigned rest=mask^(1u<<i);int value=0,sign=1;
    for(unsigned opts=rest;opts;opts&=opts-1){
        int j=__builtin_ctz(opts);
        value+=sign*((g[i]>>j&1)?1:-1)*pf(g,rest^(1u<<j));
        sign=-sign;
    }
    return value;
}
int main(){
    vector<Graph> previous(1);
    for(int n=1;n<=7;++n){
        set<uint64_t> seen;vector<Graph> curr;unsigned bit=1u<<(n-1);
        for(auto p:previous)for(unsigned fan=0;fan<bit;++fan){
            Graph g=p;g[n-1]=fan;
            for(int i=0;i<n-1;++i)if(!(fan>>i&1))g[i]|=bit;
            if(!seen.insert(canonical(g,n)).second)continue;
            curr.push_back(g);
            if(n<3 || n%2==0)continue;
            vector<int>w;int denominator=0,first=0;
            for(int i=0;i<n;++i){
                int x=pf(g,((1u<<n)-1)^(1u<<i))*(i%2?-1:1);
                if(!i)first=x>0?1:-1;w.push_back(x*first);
                denominator=gcd(denominator,x*first);
            }
            if(*min_element(w.begin(),w.end())<=0)continue;
            for(int& x:w)x/=denominator;
            for(int i=0;i<n;++i){
                int sum=0;for(int j=0;j<n;++j)if(i!=j)sum+=(g[i]>>j&1?1:-1)*w[j];
                if(sum)return 1;
            }
            cout<<n;for(auto x:w)cout<<" "<<x;cout<<" rows";for(int i=0;i<n;++i)cout<<" "<<g[i];cout<<"\n";
        }
        previous=std::move(curr);
    }
}
