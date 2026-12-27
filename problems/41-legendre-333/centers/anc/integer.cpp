// Independent check after decoding the two sign words. Both loops
// use ordinary cyclic coordinates. No moment or symmetry tests here.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

using Word = std::array<int,333>;
Word signs() {
    std::array<uint64_t,9> m{};
    for(auto& a:m) {
        std::cin>>a;
        assert(std::cin && (a>>37)==0);
    }
    Word x{};
    int total=0;
    for(int i=0;i<333;++i){
        x[i]=1-2*int((m[i%9]>>(i%37))&1);
        total+=x[i];
    }
    assert(total==1);
    return x;
}
int main(){
    int index;
    while(std::cin>>index){
        auto a=signs();
        auto b=signs();
        std::cout<<index;
        for(int t=0;t<333;++t){
            int y=0;
            for(int j=0;j<333;++j){
                int h=(j+t)%333;
                y+=a[j]*a[h]+b[j]*b[h];
            }
            std::cout<<' '<<y;
        }
        std::cout<<'\n';
    }
}
