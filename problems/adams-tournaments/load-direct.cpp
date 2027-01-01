// Independently count cycles of the tournament, of its one-arc
// deletions and of the reversed tournaments, rooting at the least label.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Row = unsigned;
using Graph = std::vector<Row>;
using Count = std::uint64_t;
using Profile = std::array<Count,19>;

static Row bit(int i) { return Row(1)<<i; }
static int pop(Row x) { return __builtin_popcount(x); }
static int first(Row x) { assert(x); return __builtin_ctz(x); }

static bool edge(const Graph& g, int i, int j) { return g[i]&bit(j); }

// The least label of the set is permanent. Count a path whenever it can
// close, and also extend that same path with every admissible unused label.
static Profile cycles(const Graph& g) {
    int n=int(g.size());
    Row all=bit(n)-1;
    std::vector<Profile> dp(bit(n), Profile{});
    Profile total{};
    for (int i=0; i<n; ++i) dp[bit(i)][i]=1;
    for (Row a=1; a<=all; ++a) {
        int root=first(a);
        Row unused=(all^a)&~(bit(root)-1);
        for (Row b=a; b; b&=b-1) {
            int last=first(b);
            Count mass=dp[a][last];
            if (!mass) continue;
            if (edge(g,last,root)) total[pop(a)]+=mass;
            for (Row e=g[last]&unused; e; e&=e-1) {
                int z=first(e);
                dp[a|bit(z)][z]+=mass;
            }
        }
    }
    assert(total[1]==0 && total[2]==0);
    return total;
}

int main() {
    int n;
    while (std::cin>>n) {
        assert(3<=n && n<=18);
        Graph g(n);
        for(auto& x:g) { std::cin>>x; assert(std::cin && x<bit(n)); }
        auto base=cycles(g);
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(edge(g,i,j)){
            assert(!edge(g,j,i));
            g[i]^=bit(j);
            auto unchanged=cycles(g);
            g[j]^=bit(i);
            auto after=cycles(g);
            g[j]^=bit(i);
            g[i]^=bit(j);
            std::cout<<i<<' '<<j;
            for(int k=3;k<=n;k++){
                assert(unchanged[k]<=base[k] && unchanged[k]<=after[k]);
                std::cout<<' '<<base[k]-unchanged[k]<<' '<<after[k]-unchanged[k];
            }
            std::cout<<'\n';
        }
        std::cout<<std::flush;
    }
    assert(std::cin.eof());
}
