// Index the moment equations by their weighted projective point.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <ctime>
using namespace std;
using U=uint64_t;
using W=array<int,9>;
using M=array<int,8>;
constexpr W goals[2][2]={
 {{7,7,-11,7,-1,-1,1,-7,-1},{7,7,1,-1,-13,1,-1,1,-1}},
 {{7,7,-11,-1,-7,7,-1,1,-1},{7,1,1,7,-1,-1,1,-13,-1}}
};
int mod(int x){int r=x%37;return r<0?r+37:r;}
M test(W x,W v){
 M r{};
 for(int j=0;j<9;++j)for(int t=1;t<=4;++t){
   int k=(j+t)%9,h=v[k]-v[j],b=x[j]*x[k]*h;
   r[t-1]+=b;r[t+3]+=b*h;
 }
 for(int& t:r)t=mod(t);return r;
}
int inv[37];
U key(M v,int s){
 int i=0;while(i<8&&!v[i])++i;
 if(i==8)return 0;
 int m=inv[v[i]],u=i<4?m*m*s:m;
 U r=i+1;
 for(int j=i<4?0:4;j<8;++j)if(j!=i)r=37*r+mod(v[j]*(j<4?m:u));
 return r;
}
struct Part{W a;int n;};
vector<Part> patterns;
void build(W w,int i,int n){
 if(i==9){patterns.push_back({w,n});return;}
 for(int j=0;j<=min(n+1,3);++j){
    w[i]=j;build(w,i+1,max(n,j));
 }
}
W decode(int code){
 int a=code>>11,b=code%2048/37,c=(code%2048)%37;
 W v=patterns[a].a;
 for(int& x:v)x=x<=1?x:x==2?b:c;
 return v;
}
template<class Emit>void all(W z,Emit e){
 for(int j=0;j<int(patterns.size());j++){
   auto p=patterns[j];
   int n=p.n;
   for(int a=n>=2?2:0;a<(n>=2?37:1);++a)
   for(int b=n>=3?2:0;b<(n>=3?37:1);++b)if(n<3||b!=a){
      int c=(j<<11)+37*a+b;W v=decode(c);
      assert(v==[&]{W t=p.a;for(int& u:t)u=u==2?a:u==3?b:u;return t;}());
      e(c,v,test(z,v));
   }
 }
}
int main(int argc,char**argv){
 assert(argc==2);int k=atoi(argv[1]);assert(k==0||k==1);
 for(int x=1;x<37;++x)for(int y=1;y<37;++y)if(x*y%37==1)inv[x]=y;
 build({},1,0);assert(patterns.size()==11051);
 vector<U> db;db.reserve(9400000);
 const U shift=25,low=(U(1)<<shift)-1;
 auto append=[&](int c,W,M v){
    assert(c>=0&&U(c)<=low&&key(v,1)<(U(1)<<(64-shift)));
    db.push_back((key(v,1)<<shift)+c);
 };
 all(goals[k][0],append);
 sort(db.begin(),db.end());
 cerr<<"build "<<db.size()<<' '<<double(clock())/CLOCKS_PER_SEC<<"\n";
 // High bits of key, except very small first-coordinate classes.
 const int B=19;
 const U D=U(1)<<B;
 vector<int> head(D+1);int j=0;
 for(U b=0;b<=D;++b){
    while(j<int(db.size())&&(db[j]>>(64-B))<b)++j;
    head[b]=j;
 }
 long long small=0,kept=0,todo=0,joins=0;
 all(goals[k][1],[&](int,W vb,M b){
    ++todo;
    U q=key(b,-1)<<shift,pos=q>>(64-B);
    auto end=db.begin()+head[pos+1];
    for(auto u=lower_bound(db.begin()+head[pos],end,q);u!=end&&(*u&~low)==q;++u){
       W va=decode(*u&low);
       M a=test(goals[k][0],va);
       bool delta0=va==W{}||vb==W{};
       ++joins;
       for(int mul=1;mul<(delta0?2:37);++mul){
          bool ok=true;
          for(int i=0;i<8;++i)if(mod(a[i]+mul*(i<4?1:mul)*b[i])){ok=false;break;}
          if(!ok)continue;
          W w=vb;for(auto& x:w)x=mod(x*mul);
          int n=0;for(int t=0;t<3;++t)for(W v:{va,w})n+=v[t]!=v[t+3]||v[t]!=v[t+6];
          if(n<=2)++small;
          ++kept;
          if(kept<=200000){
             cout<<"center "<<k<<' '<<n;
             for(W v:{va,w})for(int x:v)cout<<' '<<x;
             cout<<"\n";
          }
       }
    }
 });
 cerr<<"choices "<<k<<' '<<todo<<' '<<joins<<' '<<kept<<' '<<small<<' '<<double(clock())/CLOCKS_PER_SEC<<"\n";
 assert(todo==9352431&&todo==int(db.size())&&kept<=200000);
}
