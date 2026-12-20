// A single labelled tournament, two marked sets and the corresponding pivots.
// C++17, assertions enabled. Integers are signed 64-bit.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

namespace {
using Mask = unsigned;
using Graph = std::vector<Mask>;
using Count = std::int64_t;
using Table = std::vector<std::vector<Count>>;
int pc(Mask x) { return __builtin_popcount(x); }
int first(Mask x) { assert(x); return __builtin_ctz(x); }
Mask bit(int i) { return 1u << i; }

Graph base() {
    Graph g(19);
    for (int i=0;i<19;i++) for (int j=i+1;j<19;j++) {
        const int x=i<9?0:i<12?1:2, y=j<9?0:j<12?1:2;
        const int m=x==0?9:x==1?3:7;
        bool forward=x==y?j-i<=m/2:y==x+1;
        if ((i==7 || i==9) && j==12) forward=!forward;
        if (forward) g[i]|=bit(j);
        else g[j]|=bit(i);
    }
    return g;
}

Graph pivot(Graph g,Mask marked) {
    for (int i=0;i<19;i++) if (!(marked & bit(i))) g[i]|=bit(19);
    g.push_back(marked);
    return g;
}

void verify(const Graph& g) {
    const int n=int(g.size());
    assert(3<=n && n<=20);
    const Mask all=bit(n)-1;
    for (int i=0;i<n;i++) {
        assert(!(g[i] & (~all | bit(i))));
        for (int j=0;j<i;j++) assert(((g[i]>>j) ^ (g[j]>>i)) & 1);
    }
    // Any proper nontrivial module would contain a pair whose closure
    // under vertices distinguishing two members is proper.
    for (int i=0;i<n;i++) for (int j=0;j<i;j++) {
        Mask seen=bit(i),todo=bit(j);
        while (todo) {
            int s=first(todo);
            seen|=bit(s);
            todo=(todo | (g[i]^g[s])) & ~seen;
        }
        assert(seen==all);
    }
    // External neighborhoods of every nonempty proper set. Ignore
    // deletions that would leave no label outside the set.
    int connectivity=n;
    std::vector<Mask> targets(bit(n));
    for (Mask s=1;s<all;s++) {
        targets[s]=targets[s&(s-1)] | g[first(s)];
        Mask out=targets[s]&~s;
        assert(out);
        if ((s|out)!=all) connectivity=std::min(connectivity,pc(out));
    }
    int shortcuts=n;
    for (int i=0;i<n;i++) for (Mask m=g[i];m;m&=m-1) {
        int j=first(m);
        shortcuts=std::min(shortcuts,pc(g[i]&~(g[j]|bit(j))));
    }
    std::cout<<"order "<<n<<" prime 1 connectivity "<<connectivity
             <<" fewest shortcuts "<<shortcuts<<"\nrows";
    for (auto x:g) std::cout<<" "<<x;
    std::cout<<"\nscores";
    for (auto x:g) std::cout<<" "<<pc(x);
    std::cout<<std::endl;
}

std::pair<Table,Count> paths(const Graph& g) {
    const int n=int(g.size());
    assert(n<=20);
    const Mask top=bit(n);
    Table p(n,std::vector<Count>(n));
    Count cycles=0;
    std::vector<Count> dp(std::size_t(n)*(top/2));
    for (int i=0;i<n;i++) {
        std::fill(dp.begin(),dp.end(),0);
        dp[i]=1;
        const Mask root=bit(i);
        // r/n is s with the (always present) bit i removed.
        for (Mask s=root,r=0;s<top;s=(s+1)|root,r+=n) {
            Mask ends=s==root?root:s^root;
            for (;ends;ends&=ends-1) {
                int j=first(ends);
                Count number=dp[r+j];
                if (!number) continue;
                p[i][j]+=number;
                if ((g[j]&root) && !(s&(root-1))) cycles+=number;
                for (Mask a=g[j]&~s;a;a&=a-1) {
                    int v=first(a);
                    dp[r+n*bit(v-(v>i))+v]+=number;
                }
            }
        }
    }
    return {p,cycles};
}

void report(const Graph& g,const Table& p,Count cycles) {
    std::cout<<"cycles "<<cycles<<"\ntail head forward backward change new_total\n";
    int decrease=0,flat=0,increase=0;
    for (int i=0;i<int(g.size());i++) {
        assert(p[i][i]==1);
        for (Mask t=g[i];t;t&=t-1) {
            int j=first(t);
            Count d=p[i][j]-1-p[j][i];
            assert(cycles+d>0);
            decrease+=d<0; flat+=d==0; increase+=d>0;
            std::cout<<i<<" "<<j<<" "<<p[i][j]<<" "<<p[j][i]<<" "<<d<<" "<<cycles+d<<"\n";
        }
    }
    assert(decrease>0);
    std::cout<<"decreasing "<<decrease<<" equal "<<flat<<" increasing "<<increase<<std::endl;
}

void check(const Graph& g,const Table& p,Count cycles,Mask marked) {
    int d=pc(marked);
    assert(d==7);
    bool tight=true;
    Count X=0,Y=0;
    std::vector<Count> changes;
    for (int i=0;i<19;i++) {
        Count a=0,b=0;
        for (int j=0;j<19;j++) {
            if (marked&bit(j)) a+=p[j][i];
            else b+=p[i][j];
        }
        if (marked&bit(i)) {
            assert(marked&~(g[i]|bit(i)));
            assert(pc(g[i])>=d);
            if (pc(g[i])>d) tight=false;
            X+=a; Y+=b;
            changes.push_back(a-1-b);
        } else changes.push_back(b-1-a);
    }
    assert(X>=Y+d);
    assert(tight==(marked==127));
    std::cout<<"marked "<<marked<<" H"<<(tight?1:2)<<" inside "<<X<<" leaving "<<Y
             <<" excess "<<X-Y-d<<std::endl;
    Graph t=pivot(g,marked);
    verify(t);
    for (auto row:t) assert(pc(row)>=d);
    auto [q,C]=paths(t);
    assert(C==cycles+Y);
    Count out=0;
    for (int i=0;i<19;i++) {
        Count delta=marked&bit(i)?q[19][i]-1-q[i][19]:q[i][19]-1-q[19][i];
        assert(delta==changes[i]);
        if (marked&bit(i)) {
            out+=delta;
            if (tight) assert(delta>0);
        }
    }
    assert(out==X-Y-d);
    report(t,q,C);
}
}

int main() {
    Graph g=base();
    verify(g);
    auto [p,C]=paths(g);
    report(g,p,C);
    for (Mask u:{127u,191u}) check(g,p,C,u);
}
