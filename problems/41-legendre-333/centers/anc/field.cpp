// Test all sign rows whose autocorrelation has a symmetry of order 3 or 4.
// Polynomial arithmetic in F_2[T] / (1+T+...+T^36).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <map>
#include <numeric>
using namespace std;
using U=uint64_t;
constexpr U full=(U(1)<<37)-1,M=(U(1)<<36)-1,L=262145;
U product(U x,U y){
 U v=0;
 while(x){
    if(x&1)v^=y;
    x>>=1;y<<=1;
    if(y>>36)y^=full;
 }
 return v;
}
U power(U x,U n){
 U v=1;
 for(;n>0;n>>=1,x=product(x,x))if(n&1)v=product(v,x);
 return v;
}
U generator(int k){
 assert(M%k==0);
 for(int i=2;;++i){
    U u=power(i,M/k);
    assert(power(u,k)==1);
    bool ok=true;
    for(int p=2,n=k;p<=n;++p)if(n%p==0){
       if(power(u,k/p)==1)ok=false;
       do{n/=p;}while(n%p==0);
    }
    if(ok)return u;
 }
}
int pc(U x){return __builtin_popcountll(x);}
U rot(U x,int j){return ((x>>j)|(x<<(37-j)))&full;}
U move(U x,int h){
 U v=0;
 for(int j=0;j<37;++j)v|=((x>>(h*j%37))&1)<<j;
 return v;
}
U center(U w){
 int d=pc(w),t=0;
 for(int j=0;j<37;++j)if(w>>j&1)t+=j;
 int k=0;while(k*d%37!=t%37)++k;
 assert(k<37);return rot(w,k);
}
void check(int h,int m){
 U u=generator(L),v=generator(m);
 assert(power(u,L/37)!=1&&power(power(u,L/37),37)==1);
 cout<<"field "<<h<<' '<<m<<' '<<v<<' '<<u<<"\n";
 set<U> passed,missing;
 map<int,int> divisors;
 int extra=0;
 map<int,int> hist,ex;
 int j=0;
 U f=1;
 for(int i=0;i<m;++i,f=product(f,v)){
    U r=f;
    for(int k=0;k<7085;++k,r=product(r,u)){
       ++j;U x=pc(r)>18?full^r:r;
       assert(pc(x)>0&&pc(x)<=18);
       int g=0;
       for(int a=1;a<=18;++a){
          g=gcd(g,pc(x^rot(x,a))-pc(x^rot(x,a*h%37)));
          assert(g%4==0);
          if(g==4)break;
       }
       ++divisors[g/2];
       if(g){
          if(g==8&&h==10){
             cout<<"partial "<<center(x);
             for(int t=1;t<=18;t++)cout<<" "<<pc(x^rot(x,t))/2;
             cout<<"\n";++extra;
          }
          continue;
       }
       x=center(x);assert(passed.insert(x).second);
       ++hist[pc(x)];
       if(x!=move(x,h)){missing.insert(x);++ex[pc(x)];}
    }
 }
 assert(j==m*7085);
 cout<<"counts "<<h<<' '<<j<<' '<<passed.size()<<' '<<missing.size()<<"\n";
 for(auto e:hist)cout<<"weight "<<h<<' '<<e.first<<' '<<e.second<<' '<<ex[e.first]<<"\n";
 int n=0;
 for(U x:missing)if(++n<=14)cout<<"extra "<<h<<' '<<x<<"\n";
 for(auto [g,u]:divisors)cout<<"gcd "<<h<<" "<<g<<" "<<u<<"\n";
 if(h==10)assert(missing.empty()&&passed.size()==4095&&extra==180&&divisors.size()==3);
}
int main(){
 assert(power(2,37)==1);
 check(10,63);check(6,511);
}
