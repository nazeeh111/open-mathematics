// Independent cut implementation on a general subcubic graph, in vertex order.
// Each live edge is assigned a temporary slot. A state is an involution whose
// fixed points are unused slots. Two extra slots hold the exterior sources.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Key=uint64_t;
constexpr Key emptyword=0xfedcba9876543210ULL;
int get(Key k,int i){return int((k>>(4*i))&15);}
Key setto(Key k,int i,int j){return k^(Key(get(k,i)^j)<<(4*i));}
Key linkslots(Key k,int i,int j){return setto(setto(k,i,j),j,i);}
struct Vertex{
    vector<int> in,out;
};
pair<double,size_t> evaluate(const vector<Vertex>& g,int a,int b,double x){
    if(a==b)return {x,1};
    unordered_map<Key,double> d,e;
    d.emplace(emptyword,1.);
    size_t peak=1;
    for(size_t i=0;i<g.size();i++){
        auto &v=g[i];
        e.clear();
        for(auto pair:d){
            Key k=pair.first;
            double z=pair.second;
            int ends[5],r=0;
            Key h=k;
            if(int(i)==a)ends[r++]=14;
            if(int(i)==b)ends[r++]=15;
            for(int p:v.in){
                int q=get(k,p);
                if(q!=p){ends[r++]=q;h=setto(h,p,p);}
            }
            if(r==0){
                e[h]+=z;
                for(size_t l=0;l<v.out.size();l++)for(size_t m=0;m<l;m++)
                    e[linkslots(h,v.out[l],v.out[m])]+=z*x;
            }else if(r==1){
                for(int p:v.out)e[linkslots(h,p,ends[0])]+=z*x;
            }else if(r==2){
                if(ends[0]!=ends[1] && get(k,ends[0])!=ends[1])
                    e[linkslots(h,ends[0],ends[1])]+=z*x;
            }
        }
        d.swap(e);
        peak=max(d.size(),peak);
    }
    if(d.size()!=1 || !d.count(linkslots(emptyword,14,15)))throw runtime_error("unreachable target");
    return {d.begin()->second,peak};
}
int main(){
    int N,M,P;
    cout<<setprecision(17);
    while(cin>>N>>M>>P){
        vector<Vertex> g(N);
        vector<vector<int>> adj(N);
        for(int e=0;e<M;e++){
            int a,b;cin>>a>>b;
            assert(0<=a&&a<b&&b<N);adj[a].push_back(b);
        }
        vector<int> avail;for(int p=13;p>=0;p--)avail.push_back(p);
        for(int i=0;i<N;i++){
            for(int p:g[i].in)avail.push_back(p);
            for(int j:adj[i]){
                if(avail.empty())throw runtime_error("cut too large");
                int p=avail.back();avail.pop_back();
                g[i].out.push_back(p);g[j].in.push_back(p);
            }
        }
        double x=1/sqrt(2+sqrt(2.));
        for(int j=0;j<P;j++){
            int a,b;cin>>a>>b;
            auto ans=evaluate(g,a,b,x);
            cout<<ans.first<<" "<<ans.second<<endl;
        }
    }
    return cin.eof()?0:1;
}
