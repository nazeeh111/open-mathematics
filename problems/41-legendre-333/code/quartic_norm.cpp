// Degree-nine norms and arithmetic tests at 111 for the quartic margins.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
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
// Cyclic products, with no coefficient reduction until the end.
// First form t t^(3) t^(6) where superscript s sends z to z^(2^s).
static Z norm(const K& k){
    auto e=[&](int i,int s){return i?k[(cls[i]+s)%9+1]:k[0];};
    int64_t a[10]={},b[4]={};
    for(int j=0;j<10;j++){
        int d=j?rep[j-1]:0;
        for(int h=0;h<37;h++)a[j]+=e(h,0)*e((37+d-h)%37,3);
    }
    auto u=[&](int i){return i?a[cls[i]+1]:a[0];};
    for(int j=0;j<4;j++){
        int d=j?rep[j-1]:0;
        for(int h=0;h<37;h++)b[j]+=u(h)*e((37+d-h)%37,6);
    }
    auto v=[&](int i,int s){return i?b[(cls[i]+s)%3+1]:b[0];};
    Z c[4]={};
    for(int j=0;j<4;j++){
        int d=j?rep[j-1]:0;
        for(int h=0;h<37;h++)c[j]+=Z(v(h,0))*v((37+d-h)%37,1);
    }
    Z n=0;
    for(int h=0;h<37;h++){
        Z t=h?c[cls[h]%3+1]:c[0];
        n+=t*(v((37-h)%37,2)-v((38-h)%37,2));
    }
    return n;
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
static bool isprime(W p){
    if(p<=37){
        for(int x:primes)if(W(x)==p)return true;
        return false;
    }
    W t=p-1;int s=0;
    while(!(t&1))t>>=1,s++;
    for(int a:{2,3,5,7,11,13,17,19,23,29,31,37}){
        W x=modpow(a,t,p);
        if(x==1||x==p-1)continue;
        for(int i=1;i<s&&x!=p-1;i++)x=mult(x,x,p);
        if(x!=p-1)return false;
    }
    return true;
}
static W gcdw(W x,W y){
    while(y){W q=x%y;x=y;y=q;}return x;
}
static W split(W n){
    for(int i=1;i<=80;i++){
        W x=3,y=0;
        for(int k=1;k<=(1<<19);k*=2){
            y=x;
            for(int j=0;j<k;j++)x=(mult(x,x,n)+i)%n;
            for(int j=0;j<k;j+=32){
                W m=1;
                for(int r=0;r<min(k,32);r++){
                    x=(mult(x,x,n)+i)%n;
                    m=mult(m,x<y?y-x:x-y,n);
                }
                W d=gcdw(m,n);
                if(d!=1){
                    if(d!=n)return d;
                    goto retry;
                }
            }
        }
        retry:;
    }
    check(false);return 0;
}
// Montgomery arithmetic for the hot loop. Values are represented
// times 2^64. p<2^63 ensures no carry out of the double word.
struct Mod {
    U p,m,one;
    explicit Mod(U q):p(q),m(q),one((W(1)<<64)%p) {
        for(int i=0;i<6;i++)m*=2-p*m;
        m=0-m;
        check(p%2==1&&p*m==~U(0));
    }
    U mul(U a,U b)const {
        W c=W(a)*b;
        U z=U((c+W(U(c)*m)*p)>>64);
        return z>=p?z-p:z;
    }
    U plus(U a,U b)const{
        U k=a+b;return k>=p?k-p:k;
    }
    U val(U a)const{return (W(a)<<64)%p;}
    U pw(U x,U k)const{
        U a=one;
        for(;k;k>>=1,x=mul(x,x))if(k&1)a=mul(a,x);
        return a;
    }
    bool prime()const {
        U t=p-1;
        int s=__builtin_ctzll(t);t>>=s;
        for(int a:{2,3,5,7,11,13,17,19,23,29,31,37}){
            U x=pw(val(a),t);
            if(x==one||x==p-one)continue;
            for(int i=1;i<s&&x!=p-one;i++)x=mul(x,x);
            if(x!=p-one)return false;
        }
        return true;
    }
    U factor()const {
        for(int i=1;i<=80;i++){
            U x=val(3),y=0,r=val(i);
            for(int k=1;k<=(1<<19);k*=2){
                y=x;
                for(int j=0;j<k;j++)x=plus(mul(x,x),r);
                for(int j=0;j<k;j+=32){
                    U m=one;
                    for(int u=0;u<min(k,32);u++){
                        x=plus(mul(x,x),r);
                        m=mul(m,x<y?y-x:x-y);
                    }
                    U d=gcd(m,p);
                    if(d!=1){
                        if(d!=p)return d;
                        goto retry;
                    }
                }
            }
            retry:;
        }
        check(false);return 0;
    }
    int k37() const {
        U z=one;
        for(U a=2;z==one;a++)z=pw(val(a),(p-1)/37);
        U y=one,u=one;
        for(int j=1;j<37;j++){
            u=mul(u,z);
            y=mul(y,pw(plus(one,p-u),(j*j*j*j)%37));
        }
        U h=pw(y,(p-1)/37),v=one;
        for(int j=0;j<37;j++,v=mul(v,z))if(v==h)return j;
        check(false);return -1;
    }
};
static void factor(W n,vector<W>& v){
    if(n==1)return;
    W d;
    if(n>37&&n<(W(1)<<63)){
        Mod m{U(n)};
        if(m.prime()){v.push_back(n);return;}
        d=m.factor();
    }else{
        if(isprime(n)){v.push_back(n);return;}
        d=split(n);
    }
    check(1<d&&d<n&&n%d==0);
    factor(d,v);factor(n/d,v);
}
static int order(W p){
    int n=int(p%37);
    if(n==0)return 0;
    int k=1,r=n;
    while(r!=1){r=r*n%37;k++;}
    return k;
}
static bool inert(W p,int e){
    int d=order(p);
    if(d==0)return false;
    int f=d/gcd(d,4);
    check(e%f==0);
    return p%3==2&&d%4==2&&(e/f)%2;
}
static int k37(W p){
    if(p<(W(1)<<63))return Mod(U(p)).k37();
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
static void checkrow(int i,const K& v){
    Z n=norm(v);
    ++counts[0];
    if(n<=0)return;
    check(n<(Z(1)<<73)&&n%3!=0);
    ++counts[1];
    W r=n;
    vector<W> facts;
    for(auto p:primes){
        if(W(p)*p>r)break;
        if(r%p)continue;
        int a=0;
        do{facts.push_back(p);r/=p;++a;}while(r%p==0);
        if(inert(p,a))return;
    }
    factor(r,facts);
    sort(facts.begin(),facts.end());
    W product=1,last=0;
    int amt=0;
    for(size_t k=0;k<facts.size();){
        W p=facts[k];int e=0;
        while(k<facts.size()&&facts[k]==p)++k,++e,product*=p;
        if(inert(p,e))return;
        if(p%37==1)amt+=e,last=p;
    }
    check(product==W(n));
    ++counts[2];
    if(!amt)return;
    ++counts[3];
    if(amt==1&&k37(last)!=0)return;
    ++counts[4];
    cout<<i<<" "<<dec(n)<<" "<<facts.size();
    for(W p:facts)cout<<" "<<dec(p);
    for(int a:v)cout<<" "<<a;
    cout<<"\n";
}
int main(int argc,char**){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    K k;string s;
    int i=0;
    while(cin>>k[0]){
        for(int j=1;j<10;j++)check(bool(cin>>k[j]));
        for(int a:k)check(abs(a)<=350);
        check(bool(cin>>s)&&s.size()==27);
        if(argc>1){cout<<dec(norm(k))<<"\n";continue;}
        checkrow(i,k);
        ++i;
    }
    check(cin.eof());
    cerr<<"norm";for(int j=0;j<5;j++)cerr<<" "<<counts[j];cerr<<"\n";
}
