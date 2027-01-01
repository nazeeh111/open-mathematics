// Exact first and last vertex counts on tournament vertex deletions.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <iostream>
#include <cassert>
#include <vector>
#include <cstdint>
using Mask = unsigned;
using Count = uint64_t;
int first(Mask b) {return __builtin_ctz(b);}
int main() {
    int n;
    while (std::cin >> n) {
        assert(3 <= n && n <= 18);
        Mask g[18],full = (1u<<n)-1;
        for(int i=0;i<n;i++) {
            std::cin>>g[i];assert(std::cin && g[i]<=full && !(g[i]>>i&1));
            for(int j=0;j<i;j++) assert(((g[i]>>j)^(g[j]>>i))&1);
        }
        for(int rev=0;rev<2;rev++) {
            std::vector<Count> path((full+1)*n);
            Count margins[18][18][19][4]={};
            for(Mask m=1;m<=full;m++) {
                int l=__builtin_popcount(m);
                if(l>n-2)continue;
                for(Mask b=m;b;b&=b-1) {
                    int v=first(b);
                    Mask old=m^(1u<<v);
                    Count value=!old;
                    for(Mask u=old&(rev?g[v]:~g[v]);u;u&=u-1)
                        value+=path[old*n+first(u)];
                    path[m*n+v]=value;
                    if (!value) continue;
                    for(Mask rem=full^m;rem;rem&=rem-1){
                        int x=first(rem);
                        for(Mask r=g[x]&~m;r;r&=r-1){
                            int y=first(r);
                            int col=2*(g[x]>>v&1)+(g[y]>>v&1);
                            margins[x][y][l][col]+=value;
                        }
                    }
                }
            }
            for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(g[x]>>y&1){
                std::cout<<x<<" "<<y<<" "<<rev;
                for(int l=1;l<=n-2;l++)for(Count v:margins[x][y][l])std::cout<<" "<<v;
                std::cout<<"\n";
            }
        }
        std::cout<<std::flush;
    }
    assert(std::cin.eof());
}
