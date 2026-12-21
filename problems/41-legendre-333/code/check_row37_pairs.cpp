// Generate centered sign rows from two halves in a different multiplicative order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U J=(U(1)<<37)-1;
using Pair=array<U,2>;
static int bits(U x){return __builtin_popcountll(x);}
static void require(bool b){if(!b)abort();}
static constexpr int low[18]={9856,9428,8730,7780,6606,5243,3728,2106,424,-1271,-2929,-4503,-5947,-7220,-8286,-9113,-9678,-9964};
static int lower[19][19],cnt[19],root[36],rank37[37];
static U mass[19],positive[1<<18],negative[1<<18];
static int weight[1<<18],sum37[1<<18];
static vector<int> groups[37][19];
static vector<U> pool[19];
static U scale(U u,int d){
    U y=0;
    for(int i=0;i<37;i++)if(u>>i&1)y|=U(1)<<(d*i%37);
    return y;
}
static U best(U u){return min(u,scale(u,36));}
static int lag(U f,int d){return bits(f&((f>>d)|(f<<(37-d))));}
static void build(){
    for(int i=1,j=1;i<=36;i++,j=j*5%37){root[i-1]=j;rank37[j]=i;}
    for(int i=1;i<=36;i++)require(rank37[i]!=0);
    for(int i=1;i<=18;i++)for(int j=1;j<=18;j++){
        int k=i*j%37;
        lower[i][j]=low[min(k,37-k)-1];
    }
    for(int b=0;b<1<<18;b++){
        weight[b]=bits(b);
        for(int i=0;i<18;i++)if(b>>i&1){
            positive[b]|=U(1)<<root[i];
            negative[b]|=U(1)<<(37-root[i]);
            sum37[b]+=root[i];
        }
        sum37[b]%=37;
        groups[sum37[b]][weight[b]].push_back(b);
    }
}
static void admit(int k,U f,int p){
    cnt[k]++;mass[k]+=p;
    int lim=(k==18?19:k==12?17:18);
    int c[19];
    for(int j=1;j<=18;j++)c[j]=lag(f,j);
    for(int i=18;i>0;i--){
        int s=10000*(k-lim);
        for(int j=1;j<=18;j++)s+=2*lower[i][j]*c[j];
        if(s>0)return;
    }
    pool[k].push_back(f);
}
static void inventory(){
    for(int a=0;a<(1<<17);a++){
        bool ok=true;
        for(int k=1;k<18;k++)if((a>>(18-k))>(a&((1<<k)-1))){ok=false;break;}
        if(!ok)continue;
        for(int w=0;w<=18;w++){
            int t=weight[a]+w;
            if(t<11||t>18)continue;
            for(int b:groups[sum37[a]][w]){
                if(b<a)continue;
                U x=(U(a)<<18)+b;
                int orbit=36;
                for(int i=1;i<36;i++){
                    U y=(x>>i)|((x&((U(1)<<i)-1))<<(36-i));
                    if(y<=x){orbit=(y==x?i:0);break;}
                }
                if(!orbit)continue;
                U f=negative[a]|positive[b];
                for(int k:{12,13,16,18})if(k==t||k==t+1)admit(k,f|(k-t),orbit);
            }
        }
    }
}
static U stamp(U x){
    x^=x>>27;x*=0x9e3779b97f4a7c15ULL;x^=x>>25;x*=0xfffffef00000000bULL;
    return x^(x>>34);
}
// The multiset of successive pairs of difference counts is rotation-invariant.
// Hash collisions can only add tests.
static U key(U x,int lambda){
    U h=0;
    int prev=lag(x,root[17]);
    if(lambda)prev=lambda-prev;
    for(int i=0;i<18;i++){
        int v=lag(x,root[i]);if(lambda)v=lambda-v;
        h+=stamp(2000+prev*37+v);prev=v;
    }
    return h;
}
static void pairup(int g,int t,int u,int lambda){
    unordered_multimap<U,U> table;
    for(U b:pool[u])table.emplace(key(b,lambda),b);
    set<Pair> all;
    for(U a:pool[t]){
        auto range=table.equal_range(key(a,0));
        for(auto it=range.first;it!=range.second;it++)for(int d=1;d<=18;d++){
            U b=scale(it->second,d);
            bool ok=true;
            for(int j=1;j<=36;j++)if(lag(a,j)+lag(b,j)!=lambda){ok=false;break;}
            if(!ok)continue;
            Pair m{J,J};
            for(int h=1;h<=18;h++){
                Pair test{best(scale(a,h)),best(scale(b,h))};
                if(!g&&test[1]<test[0])swap(test[0],test[1]);
                m=min(m,test);
            }
            all.insert(m);
        }
    }
    cout<<"catalogue "<<g<<" "<<all.size()<<"\n";
    for(auto a:all)cout<<a[0]<<" "<<a[1]<<"\n";
}
int main(){
    build();inventory();
    for(int k:{12,13,16,18})
        cerr<<k<<" "<<cnt[k]<<" "<<mass[k]<<" "<<pool[k].size()<<endl;
    pairup(0,18,18,17);pairup(1,16,13,11);pairup(2,13,12,8);
    cerr<<"time "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
