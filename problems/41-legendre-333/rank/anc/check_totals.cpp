// Independent count of all ordered pairs at conductor nine.
// Input from totals.cpp. The lower component is distinguished by energy.
// This program recomputes all counts by cyclic products on nine integers.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;

using Nine=array<int,9>;
using Pair=array<Nine,2>;
using Point=array<int,2>;
using Data=array<int,3>;
static void require(bool b){
    if(!b){cerr<<"inconsistent primitive ninth-root data\n";exit(2);}
}
static int lag(const Nine& x,int r){
    int a=0;
    for(int i=0;i<9;i++)a+=x[i]*x[(i+r)%9];
    return a;
}
static Data signature(const Nine& x){
    int s=lag(x,2);
    return {lag(x,0)-lag(x,3),lag(x,1)-s,lag(x,4)-s};
}
static Nine move9(const Nine& x,int u,int a,int s){
    Nine y{};
    for(int i=0;i<9;i++)y[(a+u*i)%9]=s*x[i];
    for(int i=0;i<9;i++)y[i]-=y[6+i%3];
    return y;
}
static Nine least(const Nine& x,int u){
    Nine y=move9(x,u,0,1);
    for(int a=0;a<9;a++)for(int s:{1,-1})
        y=min(y,move9(x,u,a,s));
    return y;
}
static int64_t inspect(){
    set<Pair> distinct;
    int64_t count=0;
    Pair p{};
    while(cin>>p[0][0]){
        for(int k=0;k<2;k++)for(int i=0;i<3;i++){
            if(k||i)require(bool(cin>>p[k][i]));
            require(bool(cin>>p[k][i+3]));
            require(abs(p[k][i])<=14&&abs(p[k][i+3])<=14);
        }
        Data r=signature(p[0]),t=signature(p[1]);
        require(r[0]>0&&r[0]<t[0]&&r[0]+t[0]==167&&r[1]+t[1]==0&&r[2]+t[2]==0);
        for(int u:{1,2,4,5,7,8}){
            Pair s{least(p[0],u),least(p[1],u)};
            distinct.insert(s);
        }
        count++;
    }
    require(cin.eof());
    cout<<"listed "<<count<<" orbits before common Galois "<<distinct.size()<<"\n";
    return 2LL*18*18*distinct.size();
}
struct Entry{
    int x,y,n;
};
static int bucket[84][201][201];
static int64_t direct(){
    vector<Entry> v;
    for(int x=-14;x<=14;x++)for(int y=-14;y<=14;y++){
        int n=x*x-x*y+y*y;
        if(n<=167)v.push_back({x,y,n});
    }
    sort(v.begin(),v.end(),[](Entry a,Entry b){return a.n<b.n;});
    int64_t pairs=0;
    for(int pass:{0,1}){
        int high=pass?167:83;
        for(auto a:v)for(auto b:v){
            if(a.n+b.n>high)break;
            for(auto c:v){
                int n=a.n+b.n+c.n;
                if(n>high)break;
                if(!n||bool(n>83)!=bool(pass))continue;
                auto [w,x,y]=signature({a.x,b.x,c.x,a.y,b.y,c.y});
                require(n==w);
                if(!pass){
                    require(abs(x)<=100&&abs(y)<=100);
                    ++bucket[n][100+x][100+y];
                }else if(abs(x)<=100&&abs(y)<=100)
                    pairs+=bucket[167-n][100-x][100-y];
            }
        }
    }
    return 2*pairs;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int64_t n=inspect(),d=direct();
    cout<<"represented "<<n<<" direct "<<d<<endl;
    require(n==d);
}
