// Profiles with two and three nonzero residues. Use shifts d with 1<=d<=18.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <iostream>
using namespace std;
using U=uint64_t;
using Z=int64_t;
constexpr int LOW=10;
constexpr Z radius=25846200;
struct Point{int a,b;};
using Values=array<Point,18>;
static int rule[37],pos[37],k,n;
static Values weight[37],baseline;
static U visited,kept,signature;
static int c[333];
struct Record{Values val;unsigned int bits;};
static vector<Record> lefts[LOW+1];
static inline bool ok(Point x,Point y){
    Z a=x.a+y.a,b=x.b+y.b;
    return 4*(a*a+a*b+b*b)<=3*radius*radius;
}
static void delta(Values& x,const Values& y,int s){
    for(int j=0;j<18;j++){
        x[j].a+=s*y[j].a;
        x[j].b+=s*y[j].b;
    }
}
static inline void offer(Values& v,U hi,int num){
    if(num<0||num>LOW)return;
    const auto& list=lefts[num];
    visited+=list.size();
    for(const auto& low:list){
        int t=0;
        for(;t<18&&ok(v[t],low.val[t]);++t){}
        if(t!=18)continue;
        U m=hi|low.bits;
        kept++;signature+=m;
        cout<<m<<'\n';
    }
}
// Work in Gray order for the upper bits except the specified leading block.
int main(int argc,char** argv){
    assert(argc==4);
    int h=atoi(argv[1]),start=atoi(argv[2]),stop=atoi(argv[3]);
    assert(0<=h&&h<6&&0<=start&&start<stop);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int cut;
    if(!(cin>>cut)||cut!=25846028)abort();
    for(int& z:c)if(!(cin>>z))abort();
    if(h<2){rule[0]=h?5:-1;rule[2]=-1;}
    else{rule[0]=h==3?-5:1;rule[1]=h==4?-5:1;rule[2]=h==5?5:-1;}
    int s=0;
    for(int j=0;j<37;j++){
        for(int d=1;d<=18;d++){
            int u=j*9*d%333;
            weight[j][d-1]={c[u],c[(111+u)%333]};
        }
        if(!rule[j])pos[n++]=j;
        s+=rule[j];
        delta(baseline,weight[j],rule[j]?rule[j]:-3);
    }
    k=(1-s+3*n)/6;
    assert(6*k==1-s+3*n);
    assert(stop<=1<<(n-LOW));
    for(int i=0;i<(1<<LOW);i++){
        Values v{};
        for(int t=0;t<LOW;t++)if(i>>t&1)delta(v,weight[pos[t]],6);
        lefts[__builtin_popcount(i)].push_back({v,(unsigned)i});
    }
    Values w=baseline;
    int hi=start^(start>>1);
    for(int t=0;t<n-LOW;t++)if(hi>>t&1)delta(w,weight[pos[t+LOW]],6);
    for(int i=start;i<stop;i++){
        if(i!=start){
            int b=__builtin_ctz(i);
            hi^=1<<b;
            delta(w,weight[pos[b+LOW]],(hi>>b&1)?6:-6);
        }
        offer(w,U(hi)<<LOW,k-__builtin_popcount(hi));
    }
    cerr<<h<<" "<<start<<" "<<stop<<" "<<visited<<" "<<kept<<" "<<signature<<"\n";
}
