#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main(){
    constexpr int n=7, m=21, total=1<<m;
    std::array<std::array<int,n>,n> edge{};
    int e=0;
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)edge[i][j]=edge[j][i]=e++;
    std::array<std::array<uint32_t,n-1>,n> incident{};
    std::array<std::array<uint32_t,1<<(n-1)>,n> toggle{};
    for(int i=0;i<n;++i){
        std::vector<int> others;
        for(int j=0;j<n;++j)if(i!=j)others.push_back(j);
        for(int j=0;j<n-1;++j)incident[i][j]=1u<<edge[i][others[j]];
        for(int s=0;s<(1<<(n-1));++s)
            for(int j=0;j<n-1;++j)for(int k=j+1;k<n-1;++k)
                if((s>>j&1)&&(s>>k&1))toggle[i][s]|=1u<<edge[others[j]][others[k]];
    }
    std::array<std::array<uint32_t,n-2>,n-1> swapbits{};
    for(int i=0;i<n-1;++i){
        int k=0;
        for(int j=0;j<n;++j)if(j!=i && j!=i+1)
            swapbits[i][k++]=(1u<<edge[i][j])|(1u<<edge[i+1][j]);
    }
    std::vector<bool> seen(total);
    std::vector<uint32_t> orbit;
    int classes=0, covered=0;
    for(uint32_t first=0;first<total;++first){
        if(seen[first])continue;
        ++classes;
        orbit.clear();
        auto visit=[&](uint32_t g){if(!seen[g]){seen[g]=true;orbit.push_back(g);}};
        visit(first);
        for(size_t k=0;k<orbit.size();++k){
            uint32_t g=orbit[k];
            for(int i=0;i<n;++i){
                int s=0;
                for(int j=0;j<n-1;++j)s|=int(bool(g&incident[i][j]))<<j;
                visit(g^toggle[i][s]);
            }
            for(int i=0;i<n-1;++i){
                uint32_t h=g;
                for(uint32_t pair:swapbits[i]){
                    uint32_t bits=g&pair;
                    if(bits && bits!=pair)h^=pair;
                }
                visit(h);
            }
        }
        covered+=orbit.size();
        std::cout<<first<<' '<<orbit.size()<<'\n';
    }
    if(classes!=59 || covered!=total)return 1;
}
