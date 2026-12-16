// Enumerate parity-compatible vectors in two lattices. The smaller
// norm is at most half the target. Its mod-2 value sets the parity
// of every coefficient in the second basis, which has odd determinant.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using Z=int64_t;
using U=uint64_t;
using Vector=array<Z,36>;
constexpr Z S=65536;
static void check(bool b){if(!b){cerr<<"trace join failed\n";exit(2);}}
static Z floor0(Z t){return t>=0?t/S:-1-((-t-1)/S);}
static Z root(Z b){
    check(0<=b&&b<(Z(1)<<58));
    Z y=Z(sqrt(double(b)));
    while(y*y>b)--y;
    while((y+1)*(y+1)<=b)++y;
    return y;
}
struct Basis {
    Vector row[36],h,mu[36]{};
    U piv[36]{},inv[36]{};
    void read(){
        for(int i=0;i<36;i++){
            U a=0,x=U(1)<<i;
            for(int j=0;j<36;j++){
                check(bool(cin>>row[i][j])&&abs(row[i][j])<=10000);
                if(row[i][j]%2)a|=U(1)<<j;
            }
            while(a){
                int l=__builtin_ctzll(a);
                if(!piv[l]){piv[l]=a;inv[l]=x;break;}
                a^=piv[l];x^=inv[l];
            }
            check(a!=0);
            check(bool(cin>>h[i])&&h[i]>=1&&h[i]<=1000000000);
            for(int j=0;j<i;j++)check(bool(cin>>mu[i][j])&&abs(mu[i][j])<=10000000);
        }
    }
    U mask(const Vector& b)const{
        U x=0,a=0;
        for(int i=0;i<36;i++)if(b[i]%2)a|=U(1)<<i;
        while(a){int k=__builtin_ctzll(a);a^=piv[k];x^=inv[k];}
        return x;
    }
};
static Basis lattice[2];
struct Walk{
    const Basis& l;
    Vector coeff{},v{};
    U parity=0,nodes=0,leaves=0,valid=0;
    int minimum=999;
    explicit Walk(const Basis& b):l(b){}
    Z evaluate(){
        ++leaves;v.fill(0);
        for(int j=0;j<36;j++)if(coeff[j])
            for(int i=0;i<36;i++)v[i]+=coeff[j]*l.row[j][i];
        Z q=0;
        for(Z x:v)check(abs(x)<=1000000);
        for(int i=0;i<18;i++)q+=v[i]*v[i]+v[i+18]*v[i+18]-v[i+18]*v[i];
        return q;
    }
    template<bool restricted,class Fn>
    void visit(int j,Z left,Z err,Fn& finished){
        if(j<0){finished();return;}
        ++nodes;
        Z shift=0;
        for(int k=j+1;k<36;k++)shift+=l.mu[k][j]*coeff[k];
        Z width=err+root((((left+1)<<32)-1)/l.h[j]);
        Z a=-floor0(shift+width),b=floor0(width-shift);
        check(a>=-1000000&&b<=1000000);
        if(restricted&&((U(a)^(parity>>j))&1))++a;
        for(Z t=a;t<=b;t+=(restricted?2:1)){
            Z p=max(Z(0),abs(shift+t*S)-err);
            Z cost=(p*p*l.h[j])>>32;
            check(cost<=left&&cost>=0);
            coeff[j]=t;
            visit<restricted>(j-1,left-cost,err+abs(t),finished);
        }
    }
};
static void search(int flip,int maxsum){
    Walk x(lattice[flip]),y(lattice[flip^1]);
    U hits=0;
    auto first=[&](){
        Z u=x.evaluate();
        if(2*u>maxsum)return;
        if(u)x.minimum=min(x.minimum,int(u));
        ++x.valid;
        y.parity=y.l.mask(x.v);
        auto second=[&](){
            Z v=y.evaluate();
            for(int i=0;i<36;i++)check((x.v[i]-y.v[i])%2==0);
            if(u+v>maxsum||u+v==0||v<u||(flip&&v==u))return;
            ++hits;
            cout<<"pair "<<flip<<" "<<u<<" "<<v;
            for(auto* w:{&x.v,&y.v})for(Z t:*w)cout<<" "<<t;
            cout<<"\n";
        };
        y.visit<true>(35,2*(maxsum-u)*S,0,second);
    };
    x.visit<false>(35,2*(maxsum/2)*S,0,first);
    cout<<"step "<<flip<<" "<<x.nodes<<" "<<x.leaves<<" "<<x.valid<<" "<<x.minimum
        <<" "<<y.nodes<<" "<<y.leaves<<" "<<hits<<endl;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int target;
    check(bool(cin>>target)&&target>=1&&target<=260);
    for(auto& a:lattice)a.read();
    int more;check(!(cin>>more)&&cin.eof());
    search(0,target);search(1,target);
}
