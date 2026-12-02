// Direct least-vertex cycle counts and independent endpoint path counts for the circulant fixture.
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
constexpr int n=13;
using Graph=array<unsigned,n>;
unsigned bit(int i){return 1u<<i;}
int first(unsigned m){return __builtin_ctz(m);}
int64_t census(const Graph& g){
    int64_t total=0;
    auto walk=[&](auto&& self,int root,int u,unsigned available)->void{
        if(g[u]&bit(root))++total;
        for(unsigned opts=g[u]&available;opts;opts&=opts-1){
            int v=first(opts);self(self,root,v,available^bit(v));
        }
    };
    for(int root=0;root<n;++root)walk(walk,root,root,(bit(n)-1)&~((2u<<root)-1));
    return total;
}
pair<int,bool> weak(const Graph& g){
    array<array<int64_t,n>,n> p{};
    for(int s=0;s<n;++s){
        auto extend=[&](auto&& self,int u,unsigned available)->void{
            for(unsigned opts=g[u]&available;opts;opts&=opts-1){
                int v=first(opts);++p[s][v];self(self,v,available^bit(v));
            }
        };
        extend(extend,s,(bit(n)-1)^bit(s));
    }
    int nonnegative=0;
    Graph w{};
    for(int i=0;i<n;++i)for(unsigned opts=g[i];opts;opts&=opts-1){
        int j=first(opts);
        if(p[i][j]>p[j][i]){++nonnegative;w[i]|=bit(j);}
    }
    // Transitive closure, independent of the search's topological-sort test.
    for(int k=0;k<n;++k)for(int i=0;i<n;++i)if(w[i]&bit(k))w[i]|=w[k];
    for(int i=0;i<n;++i)if(w[i]&bit(i))return {nonnegative,true};
    return {nonnegative,false};
}
void flip(Graph& g,int u,int v){g[u]^=bit(v);g[v]^=bit(u);}
int main(){
    Graph g{};unsigned row=2458;
    for(int i=0;i<n;++i){g[i]=row;row=((row<<1)&(bit(n)-1))|(row>>(n-1));}
    auto base=census(g);
    map<int64_t,int> sd,td;
    map<int,int> weakSizes;
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
        flip(g,i,j);++sd[census(g)-base];flip(g,i,j);
        for(int k=j+1;k<n;++k)if((g[i]&bit(j))!=0 ? (g[j]&bit(k)) && (g[k]&bit(i))
                                                         : (g[i]&bit(k)) && (g[k]&bit(j))){
            flip(g,i,j);flip(g,i,k);flip(g,j,k);
            ++td[census(g)-base];
            auto [count,cyclic]=weak(g);
            if(cyclic){cerr<<"weak cycle after flipping "<<i<<" "<<j<<" "<<k<<endl;return 1;}
            ++weakSizes[count];
            flip(g,i,j);flip(g,i,k);flip(g,j,k);
        }
    }
    cout<<"cycle count "<<base<<"\nsingle-edge delta and multiplicity\n";
    for(auto [d,m]:sd)cout<<d<<" "<<m<<"\n";
    cout<<"triangle-switch delta and multiplicity\n";
    for(auto [d,m]:td)cout<<d<<" "<<m<<"\n";
    cout<<"nondecreasing edge count after switch and multiplicity (all acyclic)\n";
    for(auto [d,m]:weakSizes)cout<<d<<" "<<m<<"\n";
}
