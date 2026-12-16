// Norm, factorization and character sieve for both sextic searches.
#pragma once
#include "ortho.hpp"
#include <numeric>
#include <map>
using Z=__int128_t;
using K=array<int,7>;
static int orbit[37],rep[7],ctable[6];
static vector<int> primes;
static void init(){
    prepare();
    for(int i=2;i<=500;i++){
        bool ok=true; for(int p:primes)if(i%p==0)ok=false;
        if(ok)primes.push_back(i);
    }
    orbit[0]=6;
    for(int i=0,y=1;i<36;i++,y=2*y%37){
        orbit[y]=i%6;ctable[i%6]+=cosine[9*y];
        if(i<6)rep[i]=y;
    }
}
using W=__uint128_t;
struct Mod {
    U p,m,one;
    explicit Mod(U q):p(q),m(q),one((W(1)<<64)%p) {
        for(int i=0;i<6;i++)m*=2-p*m;
        m=0-m;
        need(p%2==1&&p*m==~U(0));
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
        need(false);return 0;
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
        need(false);return -1;
    }
};
// Norm of a period element in Q(zeta_37)^H6.
static U field(const K& a){
    auto at=[&](int j,int t){return j?a[(orbit[j]+t)%6]:a[6];};
    // Pair the conjugates with shifts 0 and 3. Product now has period three.
    int64_t v[4]={};
    auto pos=[](int j){return j==3?0:rep[j];};
    for(int i=0;i<=3;i++){
        int d=pos(i);
        for(int j=0;j<37;j++)v[i]+=at(j,0)*at((37+d-j)%37,3);
    }
    auto val=[&](int j,int t){return j?v[(orbit[j]+t)%3]:v[3];};
    int64_t b[4]={};
    for(int i=0;i<=3;i++){
        int d=pos(i);
        for(int j=0;j<37;j++)b[i]+=val(j,0)*val((37+d-j)%37,1);
    }
    Z ret=0;
    for(int j=0;j<37;j++)ret+=Z(b[j?orbit[j]%3:3])*(val((37-j)%37,2)-val((38-j)%37,2));
    if(ret<=0)return 0;
    need(ret<=Z(5000000)*5000000);return U(ret);
}
static inline U mul(U a,U b,U p){return (W(a)*b)%p;}
static inline U pow0(U a,U e,U p){U u=1;for(;e;e>>=1,a=mul(a,a,p))if(e&1)u=mul(u,a,p);return u;}
static void divide(U x,vector<U>& factors){
   if(x==1)return;
   if(x<=500){factors.push_back(x);return;} // trial division already done
   Mod a(x);
   if(a.prime()){factors.push_back(x);return;}
   U d=a.factor();
   need(d>1&&d<x&&x%d==0);
   divide(d,factors);divide(x/d,factors);
}
static int period(U p){
    need(p%37!=0);
    int y=int(p%37),i=1;
    for(;y!=1;i++)y=(y*int(p%37))%37;
    return i;
}
static bool forbidden(U p,int a,bool mixed){
    int d=period(p),f=d/gcd(6,d);
    need(a%f==0);
    return (a/f)%2 && (mixed ? (p%3==2&&d%4==2) : d%2==0);
}
static bool factors(U n,vector<U>& ps,bool mixed){
    need(n>0&&n%37!=0);
    U t=n;
    for(U p:primes){
        if(p*p>t)break;
        if(t%p)continue;
        int k=0;
        do{t/=p;++k;ps.push_back(p);}while(t%p==0);
        if(forbidden(p,k,mixed))return false;
    }
    divide(t,ps); sort(ps.begin(),ps.end());
    U u=1;
    for(size_t i=0;i<ps.size();){
        U p=ps[i];int k=0;
        while(i<ps.size()&&p==ps[i])++k,++i,u*=p;
        if(forbidden(p,k,mixed))return false;
    }
    need(u==n);return true;
}
static int k37(U p){return Mod(p).k37();}
static map<U,int> sym;
static U powroot(U p,int a){
    U x=1;
    for(U j=2;x==1;j++)x=pow0(j,(p-1)/37,p);
    U y=p;for(int i=1;i<a;i++){y*=p;x=pow0(x,p,y);}
    need(pow0(x,37,y)==1&&x%p!=1);return x;
}
struct Place {U p; int pos,e,c;};
using Places=vector<Place>;
static Places choices(const K& k,const vector<U>& ps){

    map<U,int> es;
    for(U p:ps)if(p%37==1)es[p]++;
    Places v;
    for(auto [p,a]:es){
        U z=powroot(p,a),y=1;for(int j=0;j<a;j++)y*=p;
        if(!sym.count(p))sym[p]=k37(p);
        int seen=0;
        for(int i=0;i<6;i++){
            int h=1<<i;
            U t=pow0(z,h,y),m=0;
            for(int l=36;l>=0;l--)m=(mul(t,m,y)+400*y+k[orbit[l]])%y;
            int e=0;
            while(e<a&&m%p==0){e++;m/=p;}
            seen+=e;
            if(e)v.push_back({p,h,e,int(sym[p]*pow0(h,31,37)%37)});
        }
        need(seen==a);
    }
    return v;
}
static bool eligible(const Places& v,int j,int sum,bool used){
    if(j<0)return used&&sum%37==0;
    int k=v[j].e,l=v[j].c;
    if(eligible(v,j-1,sum,used))return true;
    // Subtracting the minimum in each triple preserves the character.
    for(int a=0;a<=k;a++)for(int b=0;b<=k;b++)for(int c=0;c<=k;c++){
        if((a&&b&&c)||(!a&&!b&&!c))continue;
        if(eligible(v,j-1,sum+(a+10*b+26*c)*l,true))return true;
    }
    return false;
}
