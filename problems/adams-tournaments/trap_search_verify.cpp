// Direct simple-cycle census, rooted at the least vertex of each cycle.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Graph=array<unsigned,16>;
struct Census {
    int64_t total=0;
    array<array<int64_t,16>,16> edge{};
};

Census census(const Graph& g,int n,bool incidence) {
    Census c;
    array<int,16> seq{};
    auto visit=[&](auto&& self,int len,unsigned available)->void {
        int v=seq[len-1];
        if(g[v] & (1u<<seq[0])) {
            ++c.total;
            if(incidence) {
                for(int k=1;k<len;++k) ++c.edge[seq[k-1]][seq[k]];
                ++c.edge[v][seq[0]];
            }
        }
        for(unsigned next=available & g[v];next;next&=next-1) {
            int w=__builtin_ctz(next);
            seq[len]=w;
            self(self,len+1,available^(1u<<w));
        }
    };
    for(int i=0;i<n;++i) {
        seq[0]=i;
        visit(visit,1,((1u<<n)-1)&~((2u<<i)-1));
    }
    return c;
}

// Independently recompute C in each oriented graph by extending simple paths
// from the least vertex, merging states with the same endpoint and used set.
int64_t cycleTotal(const Graph& g,int n) {
    int64_t result=0;
    for(int root=0;root<n-2;++root) {
        int m=n-1-root, bound=1<<m;
        vector<int64_t> dp(bound*m);
        for(int v=root+1;v<n;++v) if(g[root]&(1u<<v))
            dp[(1u<<(v-1-root))*m+v-1-root]=1;
        for(int s=1;s<bound;++s) for(unsigned vset=s;vset;vset&=vset-1) {
            int j=__builtin_ctz(vset), v=root+1+j;
            int64_t ways=dp[s*m+j];
            if(!ways) continue;
            if((s&(s-1)) && (g[v]&(1u<<root))) result+=ways;
            for(unsigned opts=(g[v]>>(root+1))&~s;opts;opts&=opts-1) {
                int k=__builtin_ctz(opts);
                dp[(s|(1u<<k))*m+k]+=ways;
            }
        }
    }
    return result;
}

int main() {
    string line;
    while(getline(cin,line)) {
        istringstream in(line);
        string token;int n;
        if(!(in>>token>>n) || token!="order" || n<3 || n>16) return 1;
        while(in>>token && token!="rows") {}
        Graph g{};
        for(int v=0;v<n;++v) if(!(in>>g[v]) || (g[v]>>n) || (g[v]>>v&1)) return 1;
        for(int v=0;v<n;++v) for(int w=0;w<v;++w)
            if(((g[v]>>w)&1)==((g[w]>>v)&1)) return 1;
        // Independent primality check by exhausting proper subsets.
        for(unsigned s=1;s<(1u<<n)-1;++s) if(__builtin_popcount(s)>1) {
            bool module=true;
            for(int v=0;v<n;++v) if(!(s&(1u<<v)) && (g[v]&s) && (g[v]&s)!=s) module=false;
            if(module) return 1;
        }
        Census orig;
        if(n<=13) orig=census(g,n,true);
        else orig.total=cycleTotal(g,n);
        int improving=0;
        int64_t worstNum=2,worstDen=1;
        cout<<"order "<<n<<" cycles "<<orig.total<<" changes (tail,head,delta)";
        for(int v=0;v<n;++v) for(unsigned opts=g[v];opts;opts&=opts-1) {
            int w=__builtin_ctz(opts);
            g[v]^=1u<<w;
            int64_t lost=n<=13 ? orig.edge[v][w] : orig.total-cycleTotal(g,n);
            g[w]^=1u<<v;
            auto after=n<=13 ? census(g,n,false).total : cycleTotal(g,n);
            g[v]^=1u<<w; g[w]^=1u<<v;
            int64_t delta=after-orig.total, den=max<int64_t>(1,delta+2*lost);
            if(delta<0) ++improving;
            if(static_cast<__int128>(delta)*worstDen < static_cast<__int128>(worstNum)*den) {
                worstNum=delta;worstDen=den;
            }
            cout<<" ("<<v<<','<<w<<','<<delta<<')';
        }
        cout<<" decreasing "<<improving<<" worst "<<worstNum<<'/'<<worstDen<<'\n';
    }
}
