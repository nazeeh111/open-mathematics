// Direct cycle census for the five-layer W-triangle example.
#include <algorithm>
#include <array>
#include <string>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
int n=18;
using Graph=array<unsigned,21>;
unsigned bit(int i){return 1u<<i;}
int first(unsigned m){return __builtin_ctz(m);}
Graph example(){
    Graph g{};
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
        int a=i/3,b=j/3,d=(j%3-i%3+3)%3;
        bool forward=a==b?d==1:(a==0?d<(b==1?2:1):true);
        if(forward)g[i]|=bit(j);else g[j]|=bit(i);
    }
    return g;
}
int64_t cycles(const Graph& g){
    int64_t total=0;
    for(int r=0;r<n-2;++r){
        int m=n-r-1;unsigned bound=bit(m);
        vector<int64_t> dp(static_cast<size_t>(m)*bound);
        for(int i=r+1;i<n;++i)if(g[r]&bit(i))dp[bit(i-r-1)*m+i-r-1]=1;
        for(unsigned used=1;used<bound;++used)for(unsigned ends=used;ends;ends&=ends-1){
            int j=first(ends),v=r+1+j;
            int64_t ways=dp[used*m+j];
            if(!ways)continue;
            if(g[v]&bit(r))total+=ways;
            for(unsigned next=(g[v]>>(r+1))&~used;next;next&=next-1){
                int k=first(next);dp[(used|bit(k))*m+k]+=ways;
            }
        }
    }
    return total;
}
int main(int argc,char** argv){
    if(argc==2 && std::string(argv[1])=="sources"){
        for(n=9;n<=21;n+=3){
            auto g=example();auto before=cycles(g);int bottom=n-3;
            int64_t topMax=INT64_MIN,bottomMax=INT64_MIN;
            for(int i=0;i<n;++i){
                if(g[i]&bit(3)){
                    g[i]^=bit(3);g[3]^=bit(i);
                    topMax=std::max(topMax,cycles(g)-before);
                    g[i]^=bit(3);g[3]^=bit(i);
                }
                if(g[bottom]&bit(i)){
                    g[bottom]^=bit(i);g[i]^=bit(bottom);
                    bottomMax=std::max(bottomMax,cycles(g)-before);
                    g[bottom]^=bit(i);g[i]^=bit(bottom);
                }
            }
            cout<<n/3-2<<" "<<before<<" "<<topMax<<" "<<bottomMax<<endl;
        }
        return 0;
    }
    if(argc==2 && std::string(argv[1])=="boundary"){
        for(int mask=0;mask<8;++mask){
            auto g=example();
            for(int i=3;i<6;++i)for(int j=15;j<18;++j){
                bool forward=mask&bit((j%3-i%3+3)%3);
                if(!forward){g[i]^=bit(j);g[j]^=bit(i);}
            }
            int easy=0;
            for(int i=0;i<n;++i)for(unsigned opts=g[i];opts;opts&=opts-1){
                int j=first(opts);
                easy+=!(g[i]&~g[j]&~bit(j)) && (g[j]&~g[i]&~bit(i));
            }
            auto before=cycles(g);
            g[0]^=bit(1);g[1]^=bit(0);
            cout<<mask<<" "<<easy<<" "<<before<<" "<<cycles(g)-before<<endl;
        }
        return 0;
    }
    auto g=example();auto base=cycles(g);
    cout<<"base "<<base<<"\nrows";for(int i=0;i<n;++i)cout<<" "<<g[i];cout<<endl;
    map<tuple<int,int,int>,int64_t> cache;
    int neg=0,zero=0,pos=0;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(g[i]&bit(j)){
        auto key=make_tuple(i/3,j/3,(j%3-i%3+3)%3);
        auto found=cache.find(key);
        if(found==cache.end()){
            g[i]^=bit(j);g[j]^=bit(i);auto after=cycles(g);
            g[i]^=bit(j);g[j]^=bit(i);
            found=cache.emplace(key,after-base).first;
            cout<<i<<" "<<j<<" "<<after<<" "<<found->second<<endl;
        }
        auto d=found->second;
        neg+=d<0;zero+=d==0;pos+=d>0;
    }
    cout<<"decreasing "<<neg<<" ties "<<zero<<" increasing "<<pos<<endl;
}
