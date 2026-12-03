// Direct path count at the two specified arcs, using no median or block formula.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Rows = std::vector<std::uint64_t>;

std::uint64_t paths(const Rows& g,int source,int target) {
    std::uint64_t count=0;
    auto visit=[&](auto&& self,int v,std::uint64_t free)->void {
        count+=(g[v]>>target)&1;
        for(auto bits=g[v]&free;bits;bits&=bits-1) {
            int w=__builtin_ctzll(bits);
            self(self,w,free^(1ULL<<w));
        }
    };
    visit(visit,source,((1ULL<<g.size())-1)^(1ULL<<source)^(1ULL<<target));
    return count;
}

int main(){
    for(int m=3;m<=9;++m){
        const int n=2*m+7, v=0, x=m+1, z=m+5, h=z+1, u=n-1;
        Rows g(n);
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) g[i]|=1ULL<<j;
        auto backward=[&](int j,int i){g[j]|=1ULL<<i;g[i]^=1ULL<<j;};
        backward(u,v);backward(u,x);backward(u,z);backward(x,v);
        backward(h+m-1,z);
        for(int i=0;i<m;++i){backward(u,i+1);backward(h+i,v);}
        Rows used(n);
        auto triangle=[&](int a,int b,int c){
            for(auto edge : {std::pair<int,int>{a,b},{b,c},{c,a}}){
                auto [i,j]=edge;
                assert((g[i]>>j&1) && !(used[i]>>j&1));
                used[i]|=1ULL<<j;
            }
        };
        triangle(u,1,x+3);
        for(int i=1;i<m;++i) triangle(u,i+1,h+i);
        triangle(h,v,x+3);
        for(int i=1;i<m;++i) triangle(h+i,v,2+i%(m-1));
        triangle(x,v,1); triangle(u,x,x+1); triangle(u,v,x+2);
        triangle(u,z,h); triangle(h+m-1,z,h+1);
        int backwardTriangles=0;
        for(int a=0;a<n;++a) for(int b=a+1;b<n;++b) if(g[b]>>a&1){
            assert(used[b]>>a&1);
            for(int c=b+1;c<n;++c)
                backwardTriangles+=((g[c]>>a)&(g[c]>>b)&1);
        }
        assert(backwardTriangles==1);
        auto gain=paths(g,u,v)-1,loss=paths(g,v,u);
        long long delta=static_cast<long long>(gain)-static_cast<long long>(loss);
        long long power=1;
        for(int i=1;i<m;++i)power*=3;
        assert(delta==power-23*(1LL<<(m-1))+4);
        // A separate shortcut-free forward edge has a triangle via v.
        int lastO=m;
        assert(!(g[lastO]&~g[x]&~(1ULL<<x)));
        assert((g[x]&1) && (g[v]&(1ULL<<lastO)));
        std::cout<<m<<" "<<n<<" "<<gain<<" "<<loss<<" "<<delta<<"\n";
    }
}
