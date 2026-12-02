// Optimize the common reversal change of a triangle fixed setwise by a cyclic automorphism.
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

struct Layout {
    int layers;
    vector<Graph> changes;
    Graph zero{};
    Layout(int m):layers(m){
        for(int i=0;i<m;++i) {
            Graph sw{};
            for(int a=0;a<3;++a){
                int v=3*i+a,w=3*i+(a+1)%3;
                zero[v]|=bit(w);
                sw[v]|=bit(w);sw[w]|=bit(v);
            }
            if(i)changes.push_back(sw);
            for(int j=i+1;j<m;++j)for(int d=0;d<3;++d){
                Graph f{};
                for(int a=0;a<3;++a){
                    int v=3*i+a,w=3*j+(a+d)%3;
                    zero[v]|=bit(w);
                    f[v]|=bit(w);f[w]|=bit(v);
                }
                changes.push_back(f);
            }
        }
    }
    void toggle(Graph& g,int e)const{for(int i=0;i<3*layers;++i)g[i]^=changes[e][i];}
};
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
int main(int argc,char** argv){
    if(argc!=4)return 2;
    int m=atoi(argv[1]),runs=atoi(argv[2]),steps=atoi(argv[3]),n=3*m;
    if(m<2 || m>6 || runs<1 || steps<2)return 2;
    mt19937 rng(48007+m);
    Layout model(m);
    Graph winner=model.zero;
    Score best{-2,1};
    for(int r=0;r<runs && best.delta<0;++r){
        Graph g=model.zero;
        if(r%3==2)g=winner;
        else for(int e=0;e<(int)model.changes.size();++e)if(rng()&1)model.toggle(g,e);
        auto s=evaluate(g,n);
        for(int t=0;t<steps;++t){
            if((__int128)s.delta*best.mass>(__int128)best.delta*s.mass){best=s;winner=g;}
            if(best.delta>=0)break;
            auto h=g;
            int e=rng()%model.changes.size();model.toggle(h,e);
            if(rng()%8==0)model.toggle(h,rng()%model.changes.size());
            auto q=evaluate(h,n);
            double temperature=.055*exp(-4.*t/(steps-1));
            if(q.ratio()-s.ratio()>=temperature*log((rng()+1.)/4294967297.)){s=q;g=h;}
            if((__int128)q.delta*best.mass>(__int128)best.delta*q.mass){best=q;winner=h;}
        }
    }
    cout<<n<<" "<<runs<<" "<<steps<<" "<<best.delta<<"/"<<best.mass<<" rows";
    for(int i=0;i<n;++i)cout<<" "<<winner[i];cout<<endl;
}
