// Second length-nine enumeration. Use b=(1-x)/2, sorted integer partitions
// and lexicographic canonicalization on the actual pairs of cyclic words.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,9>;
using U=uint64_t;
struct Entry { U key,code; };
static vector<Entry> small,large;
static Row a;
static int powers[]={16,64,76,112,172,256,268,304};
static bool less_through(const Row& w,int a0,int d) {
    for(int j=0;j<9;++j){
        int t=w[(a0+d*j)%9];
        if(t!=w[j])return t<w[j];
    }
    return false;
}
static int size_dihedral(const Row& w){
    for(int a0=0;a0<9;++a0){
        int i=0;while(i<9 && w[i]==w[(a0+8*i)%9])++i;
        if(i==9)return 9;
    }
    return 18;
}
static U encode(const Row& w){
    U z=0;
    for(int d:w)z=(z<<5)+d+10;
    return z;
}
static Row decode(U code){
    Row w{};
    for(int i=8;i>=0;--i){w[i]=int(code&31)-10;code>>=5;}
    return w;
}
static U rep(const Row& w,int scale){
    U z=UINT64_MAX;
    for(int t=0;t<9;++t) for(int e:{1,8}) {
        Row v;
        for(int j=0;j<9;++j)v[j]=w[(t+scale*e*j)%9];
        z=min(z,encode(v));
    }
    return z;
}
static U sig(const Row& w,bool invert) {
    U z=0;
    for(int s=1;s<=4;++s) {
        int v=0;
        for(int j=0;j<9;++j)v+=w[j]*w[(j+s)%9];
        z=(z<<9)+unsigned(200+(invert?-15-v:v));
    }
    return z;
}
static void weigh(){
    Row w=a;
    do{
        if(w[8]<w[1])continue;
        bool ok=true;
        for(int k=0;k<9&&ok;++k)if(w[k]==w[0])
            ok=!less_through(w,k,8) && (!k || !less_through(w,k,1));
        if(!ok)continue;
        int q=0;
        for(int j=0;j<3;++j){
            int t=3-2*(w[j]+w[j+3]+w[j+6]);
            q+=t*t;
        }
        int p=(3*q-1)/2;
        if(p>=668)continue;
        int m=min(p,668-p);
        if(find(begin(powers),end(powers),m)==end(powers))continue;
        bool high=p>334;
        (high?large:small).push_back({(U(m)<<36)|sig(w,high),encode(w)});
    }while(next_permutation(w.begin()+1,w.end()));
}
static void visit(int n,int lo,int s,int en) {
    if(n==9){if(!s)weigh();return;}
    for(int v=lo;v<=11&&v*(9-n)<=s;++v){
        int q=en-v*v;
        if(q<0||(s-v)*(s-v)>q*(8-n))continue;
        a[n]=v;
        visit(n+1,v,s-v,q);
    }
}
struct Counts{U keys=0,classes=0,raw=0,pairs=0,orbits=0;};
int main(){
    small.reserve(6000000);large.reserve(4700000);
    visit(0,-10,4,148);
    auto lt=[](const Entry& x,const Entry& y){return x.key<y.key;};
    sort(small.begin(),small.end(),lt);
    sort(large.begin(),large.end(),lt);
    map<int,Counts> counts;
    for(size_t i=0,j=0;i<small.size()&&j<large.size();){
        if(small[i].key<large[j].key){++i;continue;}
        if(small[i].key>large[j].key){++j;continue;}
        const U k=small[i].key;
        auto& c=counts[int(k>>36)];
        size_t u=i,v=j;
        while(u<small.size()&&small[u].key==k)++u;
        while(v<large.size()&&large[v].key==k)++v;
        ++c.keys;
        auto r=decode(small[i].code);
        bool canonical=true;
        for(int d:{2,4}){
            Row t;
            for(int x=0;x<9;++x)t[x]=r[d*x%9];
            if(sig(t,false)<sig(r,false))canonical=false;
        }
        c.classes+=canonical;
        for(size_t e=i;e<u;++e) for(size_t f=j;f<v;++f) {
            Row x=decode(small[e].code),y=decode(large[f].code);
            ++c.pairs;
            c.raw+=size_dihedral(x)*size_dihedral(y);
            auto z=make_pair(small[e].code,large[f].code);
            if(z<=make_pair(rep(x,2),rep(y,2))&&z<=make_pair(rep(x,4),rep(y,4)))++c.orbits;
        }
        i=u;j=v;
    }
    for(auto const& v:counts){
        auto c=v.second;
        cout<<v.first<<" "<<c.keys<<" "<<c.classes<<" "<<c.raw<<" "<<c.pairs<<" "<<c.orbits<<"\n";
    }
}
