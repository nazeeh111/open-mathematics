// Independent first-stage count and verification by whole orbit sizes.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
namespace {
constexpr int N=36, R=32768;
using Z=int64_t;
using V=array<int,N>;
using C=array<int,6>;
using P=array<int,2>;
void require(bool ok) {
    if(!ok){cerr<<"rank orbit check failed\n";exit(2);}
}
P rotate3(P v,int k){
    for(int j=k%3;j>0;--j)v={-v[1],v[0]-v[1]};
    return v;
}
P move9(P v,int t,int q,int a){
    if(q%3==2)v={v[0]-v[1],-v[1]};
    return rotate3(v,(q*t+a)/3);
}
int norm(int a,int b){return a*a+b*b-a*b;}
int tag,cap,price[5][5];
C ctr;
set<C> totals;
V B[N],A[6],mu[N],alpha,origin,n,h;
vector<P> ops;
Z nodes=0,leaves=0;
array<Z,28> before{},after{},covered{};
void init(){
    // Enumerate the letters of the two opposite orbits directly.
    for(auto& x:price)fill(x,x+5,100);
    vector<P> alphabet;
    for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++)if(norm(i,j)<=1)
        alphabet.push_back({i,j});
    for(P v:alphabet)for(P w:alphabet){
        if(tag>=4&&v!=w)continue;
        int s=tag?1:-1;
        P u=tag>=4?v:P{v[0]+s*w[0],v[1]+s*w[1]};
        auto& k=price[u[0]+2][u[1]+2];
        k=min(k,norm(v[0],v[1])+norm(w[0],w[1]));
    }
    for(int k=0;k<12;k++)for(int a=0;a<9;a++){
        int q=(1<<k)%9;
        C image{};
        for(int t=0;t<3;t++){
            int i=(q*t+a)%3;
            P z=move9({ctr[2*t],ctr[2*t+1]},t,q,a);
            image[2*i]=z[0];image[2*i+1]=z[1];
        }
        if(image==ctr)ops.push_back({k,a});
    }
    require(!ops.empty());
}
int eligible(const V& x,bool count){
    int m=0,k=0;
    C s{};
    for(int j=0;j<18;j++){
        int a=x[j],b=x[j+18];
        require(abs(a)<20000&&abs(b)<20000);
        int z=norm(a,b);
        if(z>cap-k)return -1;
        k+=z;
        if(max(abs(a),abs(b))>2)m=1000;
        else m+=price[a+2][b+2];
        s[2*(j/6)]+=a;s[2*(j/6)+1]+=b;
    }
    if(count)++before[k];
    if(m>27||(k==0&&tag==0))return -1;
    if(tag>=4)for(int& a:s)a*=2;
    if(tag&&!totals.count(s))return -1;
    if(count)++after[k];
    return k;
}
void mass(){
    int count;require(bool(cin>>count)&&count>=0);
    set<V> seen;
    for(int j=0;j<count;j++){
        int cost;string w;
        require(bool(cin>>cost>>w)&&w.size()==18);
        V x;
        for(int i=0;i<18;i++){
            int a=w[i]-'a';require(a>=0&&a<25);
            x[i]=a/5-2;x[i+18]=a%5-2;
        }
        require(eligible(x,false)==cost&&cost>=0);
        set<V> images;
        for(auto [k,a]:ops){
            int q=(1<<k)%9;
            V y{};
            for(int i=0;i<18;i++){
                int t=i/6;
                P v=move9({x[i],x[i+18]},t,q,a);
                int j=6*((q*t+a)%3)+(i+k)%6;
                int sign=(!tag&&((i%6+k)/6)%2)?-1:1;
                y[j]=sign*v[0];y[j+18]=sign*v[1];
            }
            if(!images.insert(y).second)continue;
            require(eligible(y,false)==cost);
            for(auto& r:A){
                int z=0;
                for(int i=0;i<N;i++)z+=r[i]*(y[i]-origin[i]);
                require(z%167==0);
            }
        }
        require(seen.insert(*images.begin()).second);
        covered[cost]+=images.size();
    }
}
void count_ball(int j,Z room,int err){
    if(j<0){
        ++leaves;
        V x=origin;
        for(int k=0;k<N;k++)if(n[k])for(int a=0;a<N;a++)x[a]+=n[k]*B[k][a];
        eligible(x,true);
        return;
    }
    ++nodes;
    Z v=alpha[j];
    for(int i=j+1;i<N;i++)v+=Z(n[i])*mu[j][i];
    Z limit=room*R*R/h[j],r=Z(sqrt(double(limit)));
    while((r+1)*(r+1)<=limit)++r;
    while(r*r>limit)--r;
    Z lo=-v-r-err,hi=-v+r+err;
    int a=int(lo>0?(lo+R-1)/R:lo/R);
    int b=int(hi<0?(hi-R+1)/R:hi/R);
    for(int k=a;k<=b;k++){
        require(abs(k)<=500);
        Z e=max(Z(0),abs(v+Z(k)*R)-err);
        n[j]=k;
        count_ball(j-1,room-e*e*h[j]/(Z(R)*R),err+abs(k));
    }
}
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    require(bool(cin>>tag>>cap)&&tag>=0&&tag<=6&&cap>=0&&cap<=27);
    for(int& x:ctr)require(bool(cin>>x)&&abs(x)<=1);
    for(int j=0;j<N;j++){
        for(int& x:B[j])require(bool(cin>>x)&&abs(x)<=20);
        require(bool(cin>>h[j])&&h[j]>=R&&h[j]<64*R);
        for(int i=0;i<j;i++)require(bool(cin>>mu[i][j])&&abs(mu[i][j])<=R);
    }
    for(int& x:origin)require(bool(cin>>x)&&abs(x)<=2);
    for(int& x:alpha)require(bool(cin>>x)&&abs(x)<64*R);
    for(auto& y:A)for(int& x:y)require(bool(cin>>x)&&x>=0&&x<167);
    int size;require(bool(cin>>size)&&size>=0);
    for(int j=0;j<size;j++){
        C c;
        for(int& k:c)require(bool(cin>>k));
        require(totals.insert(c).second);
    }
    init();
    mass();
    count_ball(N-1,2*Z(cap)*R,1);
    require(covered==after);
    cout<<"orbits "<<tag<<" "<<nodes<<" "<<leaves<<" "<<ops.size()<<endl;
    for(int k=0;k<=cap;k++)cout<<k<<" "<<before[k]<<" "<<after[k]<<"\n";
}
