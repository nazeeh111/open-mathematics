// Independent arithmetic check. Unsigned words, radix 2^64 with
// subtraction, or base 2^36 with reductions for the larger inputs.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
namespace audit {
using U=uint64_t;
using W=__uint128_t;
inline void require(bool ok){if(!ok){std::cerr<<"arithmetic audit failed\n";std::exit(2);}}
struct Small {
    using T=U;
    U p,inv,one;
    explicit Small(W n):p(n),inv(1),one((W(1)<<64)%p){
        for(int k=1;k<64;k*=2)inv+=inv*(1-p*inv);
        require(n==p&&p*inv==1);
    }
    U add(U a,U b)const{return a>=p-b?a-(p-b):a+b;}
    U mul(U a,U b)const{
        W t=W(a)*b;
        U m=U(t)*inv;
        U x=t>>64,y=(W(m)*p)>>64;
        return x>=y?x-y:p-(y-x);
    }
    U of(U a)const{return (W(a)<<64)%p;}
};
struct Large {
    using T=W;
    W p,one=1;
    explicit Large(W n):p(n){require(n<(W(1)<<73));}
    W add(W a,W b)const{return (a+b)%p;}
    W mul(W a,W b)const{
        if(p<=UINT64_MAX)return a*b%p;
        W t=(a>>36)*b%p;
        return ((t<<36)+(a&((W(1)<<36)-1))*b)%p;
    }
    W of(W a)const{return a%p;}
};
template<class M>
typename M::T power(const M& m,typename M::T a,W k){
    auto r=m.one;
    W h=1;
    while(h<=k/2)h*=2;
    for(;h;h/=2){
        r=m.mul(r,r);
        if(k&h)r=m.mul(r,a);
    }
    return r;
}
template<class T> T divisor(T a,T b){
    while(b){T t=a%b;a=b;b=t;}
    return a;
}
template<class M>
typename M::T witness(const M& m){
    using T=typename M::T;
    T n=m.p,odd=n-1;
    int s=0;
    while(odd%2==0)odd/=2,s++;
    bool prime=true;
    for(int a:{37,31,29,23,19,17,13,11,7,5,3,2}){
        T t=power(m,m.of(a),odd);
        if(t==m.one)continue;
        int j=0;
        while(j<s&&t!=n-m.one){t=m.mul(t,t);++j;}
        if(j==s){prime=false;break;}
    }
    if(prime)return n;
    for(T i=0;i<64;i++){
        T c=m.of(17+4*i),x=m.of(2+7*i);
        for(unsigned k=1;k<=1048576;k*=2){
            T y=x,prod=m.one;
            for(unsigned j=1;j<=k;j++){
                x=m.add(m.mul(x,x),c);
                prod=m.mul(prod,x>y?x-y:y-x);
                if(j==k||(j&63)==0){
                    T d=divisor(prod,n);
                    if(d==n)goto again;
                    if(d!=1)return d;
                }
            }
        }
        again:;
    }
    require(false);return 0;
}
using Factors=std::map<W,int>;
inline void decompose(W n,Factors& ps){
    if(n==1)return;
    W d=n>UINT64_MAX?witness(Large(n)):witness(Small(n));
    if(d==n){++ps[n];return;}
    require(d>1&&n%d==0);
    decompose(n/d,ps);decompose(d,ps);
}
inline Factors factor(W n){
    static const auto small=[](){
        std::vector<unsigned> p;
        for(unsigned i=2;i<=311;i++){
            bool ok=true;for(unsigned j:p)if(i%j==0)ok=false;
            if(ok)p.push_back(i);
        }
        return p;
    }();
    require(n>0&&n<(W(1)<<73));
    Factors ps;
    W v=n;
    for(auto p:small){
        if(n<=UINT64_MAX){
            U r=n;while(r%p==0)++ps[p],r/=p;
            n=r;
        }else while(n%p==0)++ps[p],n/=p;
        if(n<W(p)*p){
            if(n>1)++ps[n];
            n=1;break;
        }
    }
    decompose(n,ps);
    W x=1;
    for(auto [p,e]:ps)for(int i=0;i<e;i++){require(p>=2&&v/x>=p);x*=p;}
    require(x==v);
    return ps;
}
inline int order(W p){
    int k=p%37;require(k);
    if(k==1)return 1;
    int r=k,d=1;
    do{r=r*k%37;d++;}while(r!=1);
    return d;
}
// Evaluate the 37-character by combining conjugate factors first.
template<class M> std::pair<W,int> symbol(const M& m){
    auto u=m.one;
    for(int a=2;u==m.one;a++)u=power(m,m.of(a),(m.p-1)/37);
    auto prod=m.one;
    std::array<typename M::T,38> t;
    t[0]=m.one;
    for(int i=1;i<=37;i++)t[i]=m.mul(t[i-1],u);
    require(t[37]==m.one);
    for(int i=1;i<=18;i++){
        auto b=m.add(m.of(2),m.p-m.add(t[i],t[37-i]));
        prod=m.mul(prod,power(m,b,i*i*i*i%37));
    }
    auto v=power(m,prod,(m.p-1)/37);
    for(int i=0;i<37;i++)if(t[i]==v)return {m.mul(u,1),i};
    require(false);return {};
}
inline std::pair<W,int> character(W p){
    require(p%37==1);
    return p>UINT64_MAX?symbol(Large(p)):symbol(Small(p));
}
inline W raised(W p,int a,W z){
    W m=p;
    for(int i=1;i<a;i++){
        Large r(m*p);
        W d=(power(r,z,37)-1)/m%p;
        W e=r.mul(z,power(Large(p),37,p-2))%p;
        z+=m*((p-Large(p).mul(d,e))%p);
        m*=p;
    }
    require(power(Large(m),z,37)==1&&z%p>1);
    return z;
}
}
