// Order nine on the columns at a primitive ninth root.
// Test in the additive group of Z/2^64 Z. Every solution of the
// integer equations gives an exact match in this finite group.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using Word=array<int,9>;
using Vec=array<int,6>;
using Four=array<int,4>;
using Pair=array<int,2>;
static void need(bool b){if(!b)abort();}
static constexpr Pair H[7]={{0,0},{1,0},{0,1},{-1,-1},{-1,0},{0,-1},{1,1}};
static Word unpack(int n){
    Word w{};
    for(int i=2;i>=0;i--,n/=7){w[i]=H[n%7][0];w[i+3]=H[n%7][1];}
    return w;
}
static Vec reduce(Word w){
    Vec v;
    for(int i=0;i<6;i++)v[i]=w[i]-w[6+i%3];
    return v;
}
static int transform(int n,int k){
    Word w=unpack(n),v{};
    for(int i=0;i<9;i++)v[i*k%9]=w[i];
    Vec f=reduce(v);
    for(int j=0;j<343;j++)if(reduce(unpack(j))==f)return j;
    abort();
}
static Vec bil(const Word& x,const Word& y){
    Word w{};
    for(int i=0;i<9;i++)for(int j=0;j<9;j++)w[(9+i-j)%9]+=x[i]*y[j];
    return reduce(w);
}
static set<Pair> centers(){
    set<Pair> reps;
    int raw=0;
    for(int a=0;a<343;a++)for(int b=0;b<343;b++){
        Word u=unpack(a),v=unpack(b);
        Vec r=bil(u,u),s=bil(v,v);
        if(r[0]!=2||s[0]!=3)continue;
        for(int j=0;j<6;j++)r[j]+=s[j];
        if(r!=Vec{5})continue;
        u[0]+=9;v[0]+=9;
        r=bil(u,u);s=bil(v,v);
        for(int j=0;j<6;j++)r[j]+=s[j];
        if(r!=Vec{167})continue;
        raw++;
        Pair best{a,b};
        for(int k:{1,2,4,5,7,8})for(int l:{k,9-k})
            best=min(best,Pair{transform(a,k),transform(b,l)});
        reps.insert(best);
    }
    cout<<"centers "<<raw<<" "<<reps.size()<<endl;
    need(raw==24&&reps.size()==2);
    return reps;
}
static vector<Four> letters(int target){
    vector<Four> out;
    for(int i=0;i<2401;i++){
        int z=i,x=0,y=0;
        Four v{};
        for(int j=0;j<4;j++){
            v[j]=z%7;z/=7;
            x+=H[v[j]][0];y+=H[v[j]][1];
        }
        if(x==target&&y==0)out.push_back(v);
    }
    return out;
}
static U contribution[5][5][343][343];
static void prepare(){
    int pos[37]={4};
    for(int i=0,j=1;i<36;i++,j=j*2%37)pos[j]=i%4;
    int h[2][5][5]{};
    for(int d=0;d<2;d++)for(int j=0;j<37;j++)h[d][pos[j]][pos[(j+1+d)%37]]++;
    for(int a=0;a<343;a++)for(int b=0;b<343;b++){
        Vec v=bil(unpack(a),unpack(b));
        U u[2]{};
        U k=1;
        for(int j=0;j<2;j++)for(int z:v){
            u[j]+=k*U(z);
            k*=UINT64_C(11400714819323198485);
        }
        for(int j=0;j<5;j++)for(int l=0;l<5;l++)
            contribution[j][l][a][b]=u[0]*h[0][j][l]+u[1]*h[1][j][l];
    }
}
static vector<U> keys(int c,bool minus_side){
    vector<U> out;
    out.reserve(4165000);
    auto first=letters(1),other=letters(0);
    need(first.size()==136&&other.size()==175);
    for(auto p:first)for(auto q:other)for(auto r:other){
        int a[5]={0,0,0,0,c};
        for(int j=0;j<4;j++)a[j]=49*p[j]+7*q[j]+r[j];
        U total=0;
        for(int j=0;j<5;j++)for(int l=0;l<5;l++)
            total+=contribution[j][l][a[j]][a[l]];
        out.push_back(minus_side?0-total:total);
    }
    sort(out.begin(),out.end());
    return out;
}
int main(){
    auto C=centers();prepare();
    for(auto [a,b]:C){
        auto A=keys(a,false),B=keys(b,true);
        size_t j=0,count=0;
        for(U u:A){
            while(j<B.size()&&B[j]<u)j++;
            if(j<B.size()&&u==B[j])count++;
        }
        cout<<"pair "<<a<<" "<<b<<" "<<A.size()<<" "<<B.size()<<" matches "<<count<<endl;
    }
}
