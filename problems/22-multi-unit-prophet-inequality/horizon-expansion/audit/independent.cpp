#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <functional>
#include <cassert>
#include <vector>
#include <limits>
using i64=std::int64_t;
constexpr i64 G=64, U=i64(1)<<42;
int main(){
    std::ifstream in("hull.txt");
    for(int exp=1; exp<=575; ++exp){
        int k,T,m;
        assert(in>>k>>T>>m);
        assert(k==exp && 800<=T && T<=19400 && 2<=m && m<=1000);
        std::vector<i64> x(m),h(m),threshold;
        for(int a=0; a<m; ++a){
            assert(in>>x[a]>>h[a]);
            assert(0<=x[a]&&x[a]<=800*G&&0<=h[a]&&h[a]<=U);
            if(a==0){assert(x[0]==0); continue;}
            i64 dx=x[a]-x[a-1],dy=h[a]-h[a-1];
            assert(dx>0 && dy>=0);
            threshold.push_back((G*dy+dx-1)/dx);
        }
        assert(std::is_sorted(threshold.rbegin(),threshold.rend()));
        const i64 den=G*T;
        assert(__int128(den)*(U+T+1)+__int128(G)*U<std::numeric_limits<i64>::max());
        std::vector<i64> before(k+1),after(k+1);
        for(int i=0;i<T;++i){
            for(int j=1;j<=k;++j){
                const i64 d=before[j]-before[j-1];
                assert(d>=0);
                auto q=std::lower_bound(threshold.begin(),threshold.end(),d,std::greater<i64>())-threshold.begin();
                const i64 numerator=(den-x[q])*before[j]+x[q]*before[j-1]+G*h[q];
                after[j]=(numerator+den-1)/den;
                assert(before[j]<=after[j]&&after[j]<=U+T);
                if(k<=4||i==0||i==T-1||(i*k+j)%8192==0){
                    i64 maximum=0;
                    for(int b=0;b<m;++b) maximum=std::max(maximum,G*h[b]-x[b]*d);
                    assert(numerator==den*before[j]+maximum);
                }
            }
            before.swap(after);
        }
        std::cout<<k<<" "<<T<<" "<<before[k]<<std::endl;
    }
}
