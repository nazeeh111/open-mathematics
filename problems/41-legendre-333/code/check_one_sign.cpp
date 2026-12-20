// First sign word, even in r and fixed by the graph g.
// Input is the certified cosine table, followed by cases in exponent order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using V=array<int,13>;
using P=array<int,9>;
using U=uint64_t;
using Row=array<int,333>;
struct Pair {
  V a,q;
  P x;int g,id;
  bool read(){
     if(!(cin>>id))return false;
     for(int& t:a)cin>>t;
     for(int& t:q)cin>>t;
     cin>>g;
     for(int& t:x)cin>>t;
     if(!cin||g<0||g>2)abort();
     return true;
  }
};
static int cls[37],slot[37],pw[13],cs[333],which[3][18];
static void need(bool ok){if(!ok){cerr<<"invalid\n";exit(2);}}
static int sign(int v){need(v%3!=0);return (v+42)%6==1?1:-1;}
static int sign0(int v){return abs(v)==3?v/3:-v;}
static void init(){
  int cutoff;need(bool(cin>>cutoff)&&cutoff==25846028);
  for(int& t:cs)need(bool(cin>>t));
  cls[0]=12;
  for(int i=0,j=1;i<12;i++,j=j*2%37){
     int k=j;
     for(int e=0;e<3;e++,k=k*10%37){cls[k]=i;slot[k]=e;}
  }
  pw[0]=1;for(int i=1;i<=12;i++)pw[i]=3*pw[i-1];
  for(int g=0;g<3;g++){
     int cnt=0,v=10+111*g;
     for(int h=1;h<333;h++)if(gcd(h,333)==1){
        int m=h;
        for(int j:{1,v,v*v%333})for(int k:{1,260}){
            int r=h*j*k%333;
            m=min({m,r,333-r});
        }
        if(m==h){need(cnt<18);which[g][cnt++]=h;}
     }
     need(cnt==18);
  }
}
static int value(const Pair& data,int i,int code){
  int j=i%37,h=cls[j],r=i%9;
  if(r%3==0){
     int s=data.a[h];
     return r==0?sign0(s):(s-sign0(s))/2;
  }
  if(r%3==2)r=9-r;
  int v=data.q[h];
  if(abs(v)==3)return v/3;
  if(j==0){need(data.g==0);return sign(data.x[r]);}
  int k=(code/pw[h]+data.g*slot[j])%3;
  return k==r/3?-v:v;
}
struct C {
  int a[18]{},b[18]{};
  int u=0,v=0;
  int label=0;
};
static C operator+(C a,const C& b){
  for(int j=0;j<18;j++){a.a[j]+=b.a[j];a.b[j]+=b.b[j];}
  a.u+=b.u;a.v+=b.v;a.label+=b.label;
  return a;
}
static void include(C& c,const Pair& p,int i,int t){
   for(int j=0;j<18;j++){
      int x=which[p.g][j]*i%333;
      c.a[j]+=t*cs[x];c.b[j]+=t*cs[(x+111)%333];
   }
   if(i%9==1)c.u+=t;
   if(i%9==4)c.v+=t;
}
static bool pass(const C& l,const C& r){
   for(int i=0;i<18;i++){
       int64_t x=l.a[i]+r.a[i],y=l.b[i]+r.b[i];
       if(4*(x*x+x*y+y*y)>3*25847000LL*25847000LL)return false;
   }
   return true;
}
static void confirm(const Pair& data,int code,const C& l,const C& r){
   Row a;P x{};
   for(int i=0;i<333;i++)x[i%9]+=a[i]=value(data,i,code);
   need(x==data.x);
   for(int i=0;i<333;i++){
      need(a[i]==a[i*260%333]&&a[i]==a[i*(10+111*data.g)%333]);
      if(i<111)need(a[i]+a[i+111]+a[i+222]==(i%3?data.q:data.a)[cls[i%37]]);
   }
   C f{};
   for(int i=0;i<333;i++)include(f,data,i,a[i]);
   for(int h=0;h<18;h++)need(f.a[h]==l.a[h]+r.a[h]&&f.b[h]==l.b[h]+r.b[h]);
}
static void solve(const Pair& p,U& visits,U& total){
   C fixed{},add[12][3]{};
   int lead=12;
   for(int i=0;i<12;i++){
      if(abs(p.q[i])==1)lead=min(lead,i);
      for(int l=0;l<3;l++)add[i][l].label=pw[i]*l;
   }
   for(int i=0;i<333;i++){
       int h=cls[i%37];
       if(i%3&&h!=12&&abs(p.q[h])==1){
           for(auto& e:add[h])include(e,p,i,value(p,i,e.label));
       }else include(fixed,p,i,value(p,i,0));
   }
   vector<C> part[2];
   part[0].push_back(fixed);part[1].push_back(C{});
   for(int i=0;i<12;i++)if(abs(p.q[i])==1){
       auto& list=part[part[0].size()>part[1].size()];
       int n=int(list.size());
       list.resize(n*3);
       for(int k=0;k<n;k++){
          auto b=list[k];
          for(int u=0;u<3;u++)list[k+n*u]=b+add[i][u];
       }
   }
   map<pair<int,int>,vector<int>> find;
   for(int i=0;i<int(part[0].size());i++){
       auto& b=part[0][i];find[{b.u,b.v}].push_back(i);
   }
   vector<int> ids;
   for(auto& b:part[1]){
       auto k=find.find({p.x[1]-b.u,p.x[4]-b.v});
       if(k==find.end())continue;
       for(int i:k->second){
          auto& a=part[0][i];
          int v=a.label+b.label;
          if(p.g&&v/pw[lead]%3)continue;
          visits++;
          if(pass(a,b)){
             if(ids.empty())confirm(p,v,a,b);
             ids.push_back(v);
          }
       }
   }
   sort(ids.begin(),ids.end());
   need(adjacent_find(ids.begin(),ids.end())==ids.end());
   for(int t:ids)cout<<p.id<<" "<<t<<" "<<p.g<<"\n";
   total+=ids.size();
}
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  Pair p{};init();
  U count=0,visits=0,n=0;
  while(p.read()){
      solve(p,visits,n);
      count++;
  }
  need(cin.eof());
  cout<<"done "<<count<<" "<<visits<<" "<<n<<"\n";
}
