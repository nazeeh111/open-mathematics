// Enumerate all nonzero split-prime assignments satisfying the character at 37.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Z=__int128_t;
using K=array<int,10>;
static void check(bool x){if(!x){cerr<<"quartic norm check failed\n";exit(2);}}
static int cls[37],rep[9];
static vector<int> primes;
static void init(){
    cls[0]=9;
    for(int i=0,j=1;i<36;i++,j=2*j%37){
        cls[j]=i%9;
        if(i<9)rep[i]=j;
    }
    for(int i=2;i<=900;i++){
        bool ok=true;for(int p:primes)if(!(i%p))ok=false;
        if(ok)primes.push_back(i);
    }
}
static string dec(Z n){
    if(n<0)return "-"+dec(-n);
    string a;
    do{a+=char('0'+int(n%10));n/=10;}while(n);
    reverse(a.begin(),a.end());
    return a;
}
using W=__uint128_t;
static inline W mult(W x,W y,W p){
    if(p<=(W(1)<<64))return (x*y)%p;
    W q=((x>>50)*y)%p;
    return ((q<<50)+(x&((W(1)<<50)-1))*y)%p;
}
static W modpow(W x,W n,W p){
    W u=1;
    for(;n;n>>=1,x=mult(x,x,p))if(n&1)u=mult(u,x,p);
    return u;
}
static int k37(W p){
    W z=1;
    for(W a=2;z==1;a++)z=modpow(a,(p-1)/37,p);
    W y=1,u=1;
    for(int j=1;j<37;j++){
        u=mult(u,z,p);
        y=mult(y,modpow(1+p-u,(j*j*j*j)%37,p),p);
    }
    W h=modpow(y,(p-1)/37,p),v=1;
    for(int j=0;j<37;j++,v=mult(v,z,p))if(v==h)return j;
    check(false);return -1;
}

static U counts[10];
static W readw(){
    string t;check(bool(cin>>t));W n=0;
    for(char a:t){check(a>='0'&&a<='9');n=n*10+(a-'0');}
    check(n>0&&n<(W(1)<<73));return n;
}
struct Place{W p;int h,e,c;};
using Locs=vector<Place>;
struct Item{W p;int h,u;};
using Choice=vector<Item>;
static map<W,pair<W,int>> table;
static Locs places(const K& t,const vector<W>& factors){
    Locs v;
    for(int i=0;i<int(factors.size());){
        W p=factors[i];int a=0;
        W q=1;
        while(i<int(factors.size())&&factors[i]==p)i++,a++,q*=p;
        if(p%37!=1)continue;
        if(!table.count(p)){
            W g=1;
            for(W b=2;g==1;b++)g=modpow(b,(p-1)/37,p);
            table[p]={g,k37(p)};
        }
        auto [z,s]=table[p];
        for(int k=1;k<a;k++)z=modpow(z,p,q);
        check(modpow(z,37,q)==1&&z%p!=1);
        int total=0;
        for(int h:rep){
            W g=modpow(z,h,q),m=0;
            for(int j=36;j>=0;j--){
                int r=j?t[cls[j]+1]:t[0];
                m=(mult(g,m,q)+q*400+r)%q;
            }
            int e=0;
            while(e<a&&m%p==0)e++,m/=p;
            if(e){
                total+=e;
                int w=int(s*modpow(h,31,37)%37);
                v.push_back({p,h,e,w});
                v.push_back({p,h*6%37,e,(37-6)*w%37});
            }
        }
        check(total==a);
    }
    return v;
}
static void visit(const Locs& v,size_t i,int sum,Choice& a,vector<Choice>& out){
    if(i==v.size()){
        if(!a.empty()&&sum%37==0)out.push_back(a);
        return;
    }
    auto r=v[i];int inc=(r.p%3==2?2:1);
    for(int u=-r.e;u<=r.e;u+=inc){
        if(u)a.push_back({r.p,r.h,u});
        visit(v,i+1,sum+r.c*u,a,out);
        if(u)a.pop_back();
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    int k;
    while(cin>>k){
        W q=readw();
        int n;check(bool(cin>>n));
        vector<W> a;W t=1;
        for(int i=0;i<n;i++){
            W p=readw();t*=p;a.push_back(p);
        }
        check(t==q&&is_sorted(a.begin(),a.end()));
        K v;for(int& u:v)check(bool(cin>>u)&&abs(u)<=350);
        auto z=places(v,a);Choice tmp;vector<Choice> w;
        visit(z,0,0,tmp,w);
        counts[0]++;
        if(w.empty())continue;
        counts[1]++;counts[2]+=w.size();
        cout<<k<<" "<<w.size();
        for(const auto& c:w){
            cout<<" "<<c.size();for(auto& r:c)cout<<" "<<dec(r.p)<<" "<<r.h<<" "<<r.u;
        }
        cout<<"\n";
    }
    check(cin.eof());
    cerr<<"kappa";for(int j=0;j<3;j++)cerr<<" "<<counts[j];cerr<<"\n";
}
