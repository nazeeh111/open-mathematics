// Exact local search on regular tournaments with distinguished arc 0 -> 1.
#include <array>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Graph=array<unsigned,21>;
unsigned bit(int i){return 1u<<i;}
int first(unsigned m){return __builtin_ctz(m);}

struct Score {
    int64_t delta,mass;
    double ratio()const{return double(delta)/mass;}
};
Score evaluate(const Graph& g,int n){
    int k=n-2;
    unsigned end=bit(k);
    vector<array<int64_t,2>> dp(static_cast<size_t>(end)*k);
    array<unsigned,19> pred{};
    for(int i=0;i<k;++i)for(int j=0;j<k;++j)if(g[i+2]&bit(j+2))pred[j]|=bit(i);
    array<int64_t,2> p{};
    for(unsigned s=1;s<end;++s)for(unsigned vs=s;vs;vs&=vs-1){
        int v=first(vs),last=v+2;
        unsigned rest=s^bit(v);
        array<int64_t,2> h{};
        if(!rest)for(int start=0;start<2;++start)h[start]=bool(g[start]&bit(last));
        for(unsigned us=rest&pred[v];us;us&=us-1){
            auto const& a=dp[rest*k+first(us)];
            h[0]+=a[0];h[1]+=a[1];
        }
        dp[s*k+v]=h;
        if(g[last]&bit(1))p[0]+=h[0];
        if(g[last]&bit(0))p[1]+=h[1];
    }
    return {p[0]-p[1],max<int64_t>(1,p[0]+p[1])};
}
bool eligible(const Graph& g,int n) {
    const unsigned all=bit(n)-1;
    for(int i=0;i<n;++i)for(unsigned edges=g[i];edges;edges&=edges-1){
        int j=first(edges);
        if(!(g[i]&~g[j]&~bit(j)))return false;
    }
    for(int i=0;i<n;++i)for(int j=0;j<i;++j){
        unsigned set=bit(i)|bit(j),front=bit(j);
        while(front && set!=all){
            int v=first(front);front^=bit(v);
            unsigned more=(g[i]^g[v])&~set;
            set|=more;front|=more;
        }
        if(set!=all)return false;
    }
    return true;
}
bool better(Score a,Score b){return (__int128)a.delta*b.mass>(__int128)b.delta*a.mass;}
void flip(Graph& g,int i,int j){g[i]^=bit(j);g[j]^=bit(i);}
Graph next(Graph g,int n,mt19937& rng) {
    while(true) {
        int i=rng()%n,j=rng()%n;
        if(i==j || (i<2 && j<2))continue;
        if(!(g[i]&bit(j)))swap(i,j);
        unsigned ks=g[j]&~g[i]&~bit(i);
        if(i<2 || j<2)ks&=~3u;
        if(!ks)continue;
        int rank=rng()%__builtin_popcount(ks);while(rank--)ks&=ks-1;
        int k=first(ks);flip(g,i,j);flip(g,j,k);flip(g,k,i);return g;
    }
}
Graph start(int n,mt19937& rng) {
    Graph g{};unsigned S=bit(1);
    for(int i=2;i<=n/2;++i)S|=bit(rng()&1?i:n-i);
    for(int i=0;i<n;++i)g[i]=((S<<i)&(bit(n)-1))|(S>>(n-i));
    return g;
}
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    int n=atoi(argv[1]),runs=atoi(argv[2]),steps=atoi(argv[3]);
    if(n<7 || n>19 || n%2==0 || runs<1 || steps<2)return 2;
    mt19937 rng(n+49281);
    Score best{-2,1};Graph winner{};int tested=0;
    for(int r=0;r<runs && best.delta<0;++r) {
        Graph g;
        if(r && r%3)g=winner;
        else do{g=start(n,rng);}while(!eligible(g,n));
        Score s=evaluate(g,n);
        if(better(s,best)){best=s;winner=g;}
        for(int t=0;t<steps;++t) {
            auto h=next(g,n,rng);if(!eligible(h,n))continue;
            auto q=evaluate(h,n);++tested;
            if(better(q,best)){best=q;winner=h;}
            if(best.delta>=0)break;
            double temp=.0016*exp(-3.*t/(steps-1));
            if(q.ratio()-s.ratio()>=temp*log((rng()+1.)/4294967297.)){s=q;g=h;}
        }
    }
    cout<<n<<" "<<tested<<" "<<best.delta<<"/"<<best.mass<<" rows";
    for(int i=0;i<n;++i)cout<<" "<<winner[i];cout<<endl;
}
