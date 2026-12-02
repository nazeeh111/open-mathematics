// Exhaust the first failure of the separator-one comparison for a marked pivot of a two-cut.
#include "tournament_canonical.hpp"
#include <iostream>
#include <string>
#include <set>
using Rows=std::array<unsigned,12>;
using Matrix=std::array<std::array<int,12>,12>;
std::vector<std::vector<Graph>> generate(int nmax) {
    std::vector<std::vector<Graph>> levels(1,std::vector<Graph>(1));
    for(int n=1;n<=nmax;++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        for(const auto& parent:levels.back()) for(unsigned s=0;s<(1u<<(n-1));++s) {
            auto g=parent;g[n-1]=s;
            for(int i=0;i<n-1;++i) if(!(s>>i&1))g[i]|=1u<<(n-1);
            if(seen.insert(canonical(g,n)).second) next.push_back(g);
        }
        levels.push_back(std::move(next));
    }
    return levels;
}
bool twoStrong(const Rows& g,int n) {
    for(int d=0;d<n;++d) for(bool backward:{false,true}) {
        unsigned all=((1u<<n)-1)^(1u<<d),r=all&-all,old=0;
        while(old!=r) {
            old=r;
            for(int i=0;i<n;++i) if(i!=d) {
                if(backward && (g[i]&r))r|=1u<<i;
                if(!backward && (r>>i&1))r|=g[i]&all;
            }
        }
        if(r!=all)return false;
    }
    return true;
}
Matrix counts(const Rows& g,int n) {
    Matrix p{};
    auto grow=[&](auto&& self,int s,int v,unsigned free)->void {
        for(unsigned bits=free&g[v];bits;bits&=bits-1){
            int j=__builtin_ctz(bits);
            ++p[s][j];self(self,s,j,free^(1u<<j));
        }
    };
    for(int i=0;i<n;++i)grow(grow,i,i,((1u<<n)-1)^(1u<<i));
    return p;
}
int main(int argc,char** argv) {
    bool both=argc==2 && std::string(argv[1])=="both";
    if(argc>1 && !both) return 2;
    const auto classes=generate(7);
    for(int n=4;n<=10;++n) {
        const int y=n-2,x=n-1;
        unsigned long long checked=0;
        for(int k=1;k<=n-3;++k){
            const unsigned a=(1u<<k)-1,b=((1u<<y)-1)^a;
            for(const auto& ga:classes[k])for(const auto& gb:classes[y-k]) {
                Rows base{};
                for(int i=0;i<k;++i)base[i]=ga[i]|b;
                for(int i=k;i<y;++i)base[i]=gb[i-k]<<k;
                for(unsigned sy=0;sy<(1u<<y);++sy) {
                    // T-x must still be strong, hence y enters A and B reaches y.
                    if(!(a&sy) || !(b&~sy))continue;
                    auto h=base;h[y]=sy;
                    for(int i=0;i<y;++i)if(!(sy>>i&1))h[i]|=1u<<y;
                    auto p=counts(h,x);
                    std::vector<int> f(1u<<x);
                    std::array<int,12> sums{};
                    for(int i=0;i<x;++i)for(int j=0;j<x;++j)sums[i]+=p[i][j];
                    for(unsigned s=1;s<(1u<<x);++s) {
                        int i=__builtin_ctz(s);unsigned rest=s&(s-1);
                        f[s]=f[rest]+sums[i];
                        for(unsigned r=rest;r;r&=r-1){
                            int j=__builtin_ctz(r);
                            f[s]-=p[i][j]+p[j][i];
                        }
                    }
                    for(unsigned sx=0;sx<(1u<<x);++sx) {
                        if(!(a&sx) || !(b&~sx))continue;
                        ++checked;
                        int enter=-1,exit=-1;
                        for(unsigned m=sx&a;m;m&=m-1) {
                            int i=__builtin_ctz(m);if(f[sx^(1u<<i)]>=f[sx]){enter=i;break;}
                        }
                        if(enter<0)continue;
                        for(unsigned m=~sx&b;m;m&=m-1) {
                            int i=__builtin_ctz(m);if(f[sx^(1u<<i)]>=f[sx]){exit=i;break;}
                        }
                        if(exit<0)continue;
                        auto g=h;g[x]=sx;
                        for(int i=0;i<x;++i)if(!(sx>>i&1))g[i]|=1u<<x;
                        if(!twoStrong(g,n))continue;
                        if(both) {
                            const auto total=counts(g,n);
                            bool early=false,late=false;
                            for(int i=0;i<k;++i)
                                if((g[y]>>i&1) && total[y][i]>total[i][y]) early=true;
                            for(int i=k;i<y;++i)
                                if((g[i]>>y&1) && total[i][y]>total[y][i]) late=true;
                            if(!(early && late))continue;
                        }
                        std::cout<<"witness order "<<n<<" first_part_size "<<k<<" marked_pivot "<<x
                            <<" early "<<enter<<" late "<<exit<<" changes "<<f[sx^(1u<<enter)]-f[sx]
                            <<' '<<f[sx^(1u<<exit)]-f[sx]<<" rows";
                        for(int i=0;i<n;++i)std::cout<<' '<<g[i];
                        std::cout<<std::endl;return 0;
                    }
                }
            }
        }
        std::cout<<"exhausted "<<n<<" marked_encodings "<<checked<<std::endl;
    }
}
