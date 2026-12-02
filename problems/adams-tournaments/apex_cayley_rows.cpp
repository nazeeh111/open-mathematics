// Link with circulant.cpp compiled with -Dmain=circulant_main.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
std::vector<std::int64_t> paths(int, unsigned);

int main(int argc,char** argv) {
    int limit=argc>1?std::atoi(argv[1]):19;
    if(limit<3 || limit>19 || limit%2==0) return 1;
    for(int n=3;n<=limit;n+=2) {
        for(unsigned choice=0; choice<(1u<<(n/2)); ++choice) {
            unsigned steps=0;
            for(int d=1;d<=n/2;++d)
                steps|=1u<<((choice>>(d-1)&1u)?n-d:d);
            bool representative=true;
            for(int k=2;k<n && representative;++k) if(std::gcd(k,n)==1) {
                unsigned mask=0;
                for(int d=1;d<n;++d) if(steps>>d&1u) mask|=1u<<((d*k)%n);
                representative=mask>=steps;
            }
            if(!representative) continue;
            auto p=paths(n,steps);
            std::cout<<n<<' '<<steps;
            for(int d=0;d<n;++d) {
                std::int64_t w=0;
                for(int k=1;k<n;++k) w+=p[d*n+k]+p[((n-d)%n)*n+k];
                std::cout<<' '<<w;
            }
            std::cout<<std::endl;
        }
    }
}
