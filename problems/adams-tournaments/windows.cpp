// Recount the cycles of each modified tournament without using path margins.
// c++ -std=c++17 -O3 windows.cpp -o windows && ./windows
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
using Profile = std::array<Count,16>;

static Row bit(int i) { return Row(1)<<i; }
static int pop(Row x) { return __builtin_popcount(x); }
static int first(Row x) { assert(x); return __builtin_ctz(x); }

static bool edge(const Graph& g, int i, int j) { return g[i]&bit(j); }

static void properties(const Graph& g) {
    int n = int(g.size());
    assert(3<=n && n<=15);
    Row all = bit(n)-1;
    for (int v=0; v<n; ++v) {
        assert(!(g[v]&(~all|bit(v))));
        for (int w=0; w<v; ++w) assert(edge(g,v,w)!=edge(g,w,v));
    }
    for (Row a=1; a<all; ++a) {
        bool uniform=true, enter=false;
        for (Row b=all^a; b; b&=b-1) {
            Row s = g[first(b)]&a;
            if (s) enter=true;
            if (s && s!=a) uniform=false;
        }
        assert(enter);
        if (pop(a)>1) assert(!uniform);
    }
}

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

static Count sum(const Profile& p) {
    return std::accumulate(p.begin(),p.end(),Count(0));
}

static void print(const Profile& p,int n) {
    std::cout << " " << sum(p);
    for (int i=3;i<=n;++i) std::cout << " " << p[i];
    std::cout << "\n";
}

static void examine(Graph g) {
    properties(g);
    int n=int(g.size());
    std::cout << "n " << n << " rows";
    for (auto r:g) std::cout << " " << r;
    std::cout << "\n";
    Profile base=cycles(g);
    std::cout << "base";
    print(base,n);
    std::cout << "tail head returns total by_length_3_to_"<<n<<"\n";
    int best=0, successes=0, ties=0;
    for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) if (edge(g,i,j)) {
        int r=pop(g[j]&~g[i]&~bit(i));
        Graph other=g;
        other[i]^=bit(j);
        other[j]^=bit(i);
        Profile after=cycles(other);
        if (i==0 && j==1) {
            best=r;
            if (n==11) assert(base[3]==after[3]+1 && sum(after)==sum(base)+16);
            else for (int len=3; len<=n; ++len) assert(after[len]>base[len]);
        } else assert(r<best);
        successes+=(sum(after)<sum(base));
        ties+=(sum(after)==sum(base));
        std::cout << i << " " << j << " " << r;
        print(after,n);
    }
    assert(successes>0);
    std::cout << "decreasing " << successes << " tied " << ties << "\n";
}

int main() {
    examine({1606,440,2026,2001,1957,1865,1682,1313,577,1154,258});
    examine({32514,252,11817,23633,14501,29001,25237,17709,2654,5306,
             10610,21218,9670,19338,5910});
}
