// Second length-nine enumeration. Use b=(1-x)/2, sorted integer partitions
// and lexicographic canonicalization on the actual pairs of cyclic words.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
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
#include <cassert>
using Sig=array<int,4>;
struct Probe { Sig a,b; };
int md(int v){int r=v%37;return r<0?r+37:r;}
Probe g[2][256];
int inv[37];
void marks(int s,Row w){
 for(int j=0;j<256;++j)for(int h=1;h<=4;++h){
    int a=0,b=0;
    for(int u=j;u;u&=u-1){
       int i=__builtin_ctz(u);
       int f=(i+h)%9,p=(i+9-h)%9;
       int v=w[i]*w[p],t=w[i]*w[f];
       a+=v-t;b+=v+t-2*t*((j>>f)&1);
    }
    g[s][j].a[h-1]=md(a);g[s][j].b[h-1]=md(b);
 }
}
int id(Sig x){
 int s=0;
 for(int j:x)if(j){s=inv[j];break;}
 int i=0;for(int j:x)i=37*i+j*s%37;
 return i;
}
int hist4[19],count3=0;
void check(Row a,Row b){
 int n=0,q=0;
 for(auto p:{&a,&b})for(int& x:*p){
    x=1-2*x;
    int j=abs(x)%8;
    n+=j!=3&&j!=5;q+=x%3==0;
 }
 hist4[n]++;count3+=!q;
 marks(0,a);marks(1,b);
 int head[1024],next[256];fill(head,head+1024,-1);
 for(int j=0;j<256;++j){
    int& t=head[id(g[0][j].a)%1024];next[j]=t;t=j;
 }
 for(int j=0;j<256;++j){
    const Probe& p=g[1][j];
    for(int i=head[id(p.a)%1024];i!=-1;i=next[i]){
       if(!i&&!j)continue;
       const Probe& r=g[0][i];
       int h=0;
       while(h<4&&!p.a[h]&&!r.a[h])++h;
       int u=1,v=i&&j?36:1;
       if(h<4){
          if(!p.a[h]||!r.a[h])continue;
          u=v=md(-r.a[h]*inv[p.a[h]]);
       }
       for(int x=u;x<=v;++x){
          int m=0;
          while(m<4&&!( (p.a[m]*x+r.a[m])%37 || (p.b[m]*x*x+r.b[m])%37 ))++m;
          if(m!=4)continue;
          cout<<"pair "<<i<<' '<<j<<' '<<x;
          for(auto p:{a,b})for(int y:p)cout<<' '<<y;
          cout<<"\n";
       }
    }
 }
}
set<U> single,shared_words;
void collect(Row a,Row b,bool extended){
 bool ok[2]={true,true};U key[2]{};
 int i=0;
 for(auto w:{a,b}){
    for(int t:w)if((1-2*t)%3==0&&(!extended||abs(1-2*t)!=9))ok[i]=false;
    if(ok[i]){
       key[i]=min({rep(w,1),rep(w,2),rep(w,4)});
       single.insert(key[i]);
    }
    ++i;
 }
 if(ok[0]&&ok[1])for(U k:key)shared_words.insert(k);
}
int main(int argc,char**argv){
    bool extended=argc==2&&string(argv[1])=="exceptions";
    assert(argc==1||extended||(argc==2&&string(argv[1])=="single"));
    for(int i=1;i<37;++i)for(int j=1;j<37;++j)if(i*j%37==1)inv[i]=j;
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
            if(z<=make_pair(rep(x,2),rep(y,2))&&z<=make_pair(rep(x,4),rep(y,4))){++c.orbits;if(argc==2)collect(x,y,extended);else check(x,y);}
        }
        i=u;j=v;
    }
    if(argc==2){
        for(auto k:single){
            cout<<"word "<<shared_words.count(k);
            for(int x:decode(k))cout<<' '<<1-2*x;
            cout<<"\n";
        }
        return 0;
    }
    for(auto const& v:counts){
        auto c=v.second;
        cout<<v.first<<" "<<c.keys<<" "<<c.classes<<" "<<c.raw<<" "<<c.pairs<<" "<<c.orbits<<"\n";
    }
    cout<<"three "<<count3<<"\nfour";
    for(int j:hist4)cout<<" "<<j;
    cout<<"\n";
}
