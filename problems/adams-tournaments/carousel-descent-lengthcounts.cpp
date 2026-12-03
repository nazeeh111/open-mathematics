// Link to the paths() routine in circulant.cpp.
#include <cstdint>
#include <iostream>
#include <vector>
std::vector<int64_t> paths(int,unsigned);
int main(){
    for(int n=3;n<=19;n+=2){
        auto p=paths(n,(1u<<(1+n/2))-2);
        for(int d=1;d<=n/2;++d){
            std::cout<<n<<" "<<d;
            for(int k=2;k<n;++k)std::cout<<" "<<p[(n-d)*n+k]-p[d*n+k];
            std::cout<<'\n';
        }
    }
}
