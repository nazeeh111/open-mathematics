// Residue symbols at the primes with z+z^(-1) in the prime field.
// Work modulo X^19-1, testing equality modulo Phi_19 at the end.
// Each coefficient before reduction is at most 19*(p-1)^2.
#include <array>
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using Big=__uint128_t;
using W=array<U,19>;
static void demand(bool t){if(!t)abort();}
static U p;
static U mul(U a,U b){return (Big(a)*b)%p;}
static U pow0(U x,U k){
 U u=1;
 for(;k;k>>=1,x=mul(x,x))if(k&1)u=mul(u,x);
 return u;
}
static U root(U n){
 for(U i=2;i<p;i++){
    U v=pow0(i,(p-1)/n);
    if(v!=1)return v;
 }
 abort();
}
static U trace(U a,U n){
 U u=2,v=a;
 for(int k=63-__builtin_clzll(n);k>=0;k--){
   U z=(mul(u,v)+p-a)%p;
   if(n>>k&1){u=z;v=(mul(v,v)+p-2)%p;}
   else{v=z;u=(mul(u,u)+p-2)%p;}
 }
 return u;
}
static U qq(){
 demand(p%37==36);
 for(U a=0;a<p;a++){
    if(pow0((mul(a,a)+p-4)%p,(p-1)/2)!=p-1)continue;
    U t=trace(a,(p+1)/37);
    if(t!=2){
       demand(trace(t,37)==2);return t;
    }
 }
 abort();
}
static int k37(U z){
 U value=1,u=1;
 for(int i=1;i<37;i++){
    u=mul(z,u);
    // The omitted denominator has exponent divisible by 37.
    value=mul(value,pow0(p+1-u,i*i*i*i%37));
 }
 U w=pow0(value,(p-1)/37);
 U t=1;
 for(int i=0;i<37;++i,t=mul(t,z))if(w==t)return i;
 abort();
}
static W unit(){W x{};x[0]=1;return x;}
static W times(const W& a,const W& b){
 Big z[37]={};W v;
 for(int i=0;i<19;++i)for(int j=0;j<19;++j)z[i+j]+=Big(a[i])*b[j];
 for(int i=0;i<18;++i)v[i]=(z[i]+z[i+19])%p;
 v[18]=z[18]%p;
 return v;
}
static W decimate(const W& x,int r){
 W u;
 for(int i=0;i<19;++i)u[i*r%19]=x[i];
 return u;
}
static W power(W x,U n){
 W y=unit();
 for(;n;n>>=1){
    if(n&1)y=times(y,x);
    if(n>1)x=times(x,x);
 }
 return y;
}
static int logr(const W& x){
 for(int h=0;h<19;h++){
   bool yes=true;
   for(int i=0;i<19;i++)if((x[i]+p-(i==h))%p!=x[(h+1)%19]){yes=false;break;}
   if(yes)return h;
 }
 abort();
}
static int symbol(const W& x){
 // Write i=2^k mod 19. Then 1/i=10^k. Evaluate the product
 // with these exponents by descending k (Horner's rule).
 W e=unit();
 for(int k=17,i=10;k>=0;k--,i=i*10%19)
    e=times(power(e,10),decimate(x,i));
 // Sum the base-p digits of (p^d-1)/19 times powers of p.
 int r=int(p%19),d=1;
 for(int t=r;t!=1;t=t*r%19)++d;
 W y=unit(),large=power(e,p/19);
 int f=1;for(int j=1;j<d;j++)f=f*r%19;
 int inv=f;
 for(int j=0,t=1;j<d;j++,t=t*r%19,f=f*inv%19){
    W v=times(power(large,t),power(e,r*t/19));
    y=times(y,decimate(v,f));
 }
 return logr(y);
}
static array<int,2> k19(U s,U w){
 // Pair the terms at z and z^(-1). The products for omega^+1
 // and omega^-1 have opposite exponents modulo 19.
 U c[18];
 for(int j=0;j<18;j++){c[j]=s;s=(mul(s,s)+p-2)%p;}
 demand(c[0]==s);
 W a=unit(),b=unit();
 for(int j=17;j>=0;j--){
    W u=unit(),v=unit();U t=mul(w,w);
    u[1]=(p-mul(w,c[j]))%p;u[2]=t;
    v[1]=(p-mul(t,c[j]))%p;v[2]=w;
    auto q=times(u,power(v,18));
    a=times(power(a,14),q);
    b=times(power(b,9),q);
 }
 return {symbol(a),symbol(b)};
}
int main(){
 while(cin>>p){
   demand(p<1000000000000000ULL&&p>37&&(p%37==1||p%111==73));
   U z=p%37==1?root(37):0;
   U q=z?(z+pow0(z,p-2))%p:qq();
   U w=p%3==1?root(3):0;
   int a=z?k37(z):0;
   auto b=w?k19(q,w):array<int,2>{0,0};
   cout<<p<<" "<<z<<" "<<q<<" "<<w<<" "<<a<<" "<<b[0]<<" "<<b[1]<<"\n";
 }
}
