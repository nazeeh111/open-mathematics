// Single-word lift with a mix of 37-point rows, all checked on signs.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,9>;
using Row=array<U,9>;
constexpr U full=(U(1)<<37)-1;
int mod(int t){return (t%37+37)%37;}
int inv(int x){for(int j=1;j<=36;++j)if(mod(j*x)==1)return j;abort();}
U shift(U x,int d){return ((x<<d)|(x>>(37-d)))&full;}
int coef[10][10];
W moments(U x){
   W v{};
   for(int j=0;j<37;++j){
      int u=1-2*int(x>>j&1);
      for(int i=0;i<9;++i){v[i]+=u;u=mod(u*j);}
   }
   for(int i=1;i<9;++i)v[i]=mod(v[i]);
   assert(v[1]==0);
   return v;
}
using Dom=map<int,vector<U>>;
map<pair<int,int>,Dom> catalogue;
void init(){
   for(int i=0;i<10;++i){
      coef[i][0]=coef[i][i]=1;
      for(int j=1;j<i;++j)coef[i][j]=mod(coef[i-1][j-1]+coef[i-1][j]);
   }
   int ids[37]={12};
   for(int i=0,j=1;i<36;++i,j=2*j%37)ids[j]=i%12;
   for(int i=1;i<8191;++i){
      U x=0;for(int j=0;j<37;++j)x|=U(i>>ids[j]&1)<<j;
      W p=moments(x);
      for(int k:{1,2,4,5,7,8})assert(!p[k]);
      catalogue[{p[0],p[3]}][p[6]].push_back(x);
   }
}
struct Lift{
    W s,c,z{},piv{},freepos{};
    Row label{},y{};
    W m[9]{},v[9]{};
    Dom d[9];
    int eq[8][10]{};
    int rank=0,n=0;
    U dim=1,solved=0,tried=0,hits=0;
    bool fill(){
       bool ok=true;
       for(int i=0;i<9;++i){
          W a{};
          if(label[i]<37){
             auto it=catalogue.find({s[i],int(label[i])});
             if(it==catalogue.end())ok=false;
             else d[i]=it->second;
             a[0]=s[i];a[3]=int(label[i]);
          }else{
             U x=label[i]-37;
             assert(x&&x<full);a=moments(x);
             assert(s[i]==a[0]);d[i][0].push_back(x);
          }
          for(int q=0;q<9;++q){
             int u=1,k=0;
             for(int t=q;t>=0;--t){
                k+=u*coef[q][t]*a[t];
                if(t==6&&label[i]<37)v[i][q]=mod(u*coef[q][t]);
                u=mod(u*c[i]);
             }
             m[i][q]=mod(k);
          }
       }
       return ok;
    }
    bool build(){
       for(int r=1;r<=4;++r)for(int q:{1,2,4,5,7,8}){
          int w=0;auto& row=eq[(r-1)*2+q%2];
          for(int i=0;i<9;++i){
             int j=(i+r)%9;
             for(int a=0;a<=q;++a){
                int g=(a%2?-1:1)*coef[q][a];
                w+=g*m[i][a]*m[j][q-a];
                if(q>5){row[i]+=g*v[i][a]*m[j][q-a];row[j]+=g*m[i][a]*v[j][q-a];}
             }
          }
          if(q<=5)assert(mod(w)==0);
          else{row[9]=mod(-w);for(int& t:row)t=mod(t);}
       }
       W seq;iota(seq.begin(),seq.end(),0);
       stable_sort(seq.begin(),seq.end(),[&](int i,int j){return d[i].size()>d[j].size();});
       for(int i:seq)if(label[i]<37){
          int j=rank;while(j<8&&!eq[j][i])++j;
          if(j==8){freepos[n++]=i;dim*=d[i].size();continue;}
          swap(eq[rank],eq[j]);
          int q=inv(eq[rank][i]);
          for(auto& t:eq[rank])t=t*q%37;
          for(int k=0;k<8;++k)if(k!=rank){
              int a=eq[k][i];
              for(int l=0;l<10;++l)eq[k][l]=mod(eq[k][l]-a*eq[rank][l]);
          }
          piv[rank++]=i;
       }
       for(int i=rank;i<8;++i)if(eq[i][9])return false;
       return true;
    }
    void visit(int i){
       if(i<9){
          for(U x:d[i].at(z[i])){y[i]=shift(x,c[i]);visit(i+1);}
          return;
       }
       ++tried;
       auto h=[&](int r,int u){
          int a=0;
          for(int i=0;i<9;++i)a+=__builtin_popcountll(shift(y[i],u)^y[(i+r)%9]);
          return a;
       };
       for(int r=0;r<=4;++r)for(int u=1;u<37;++u)if(h(r,u)!=h(r,10*u%37))return;
       ++hits;cout<<"word";for(U x:y)cout<<' '<<x;cout<<'\n';
    }
    void solve(int i){
       if(i<n){
          int t=freepos[i];
          for(const auto& a:d[t]){z[t]=a.first;solve(i+1);}
          return;
       }
       for(int k=0;k<rank;++k){
          int j=piv[k],val=eq[k][9];
          for(int v=0;v<n;++v){int t=freepos[v];val-=eq[k][t]*z[t];}
          z[j]=mod(val);
          if(!d[j].count(z[j]))return;
       }
       ++solved;
       visit(0);
    }
};
int main(){
   init();int k=0,empty=0,ok=0;U tries=0,solved=0,found=0;string tag;
   map<pair<int,int>,int> ranks;
   while(cin>>tag){
      Lift t{};
      assert(tag=="case");
      for(auto& v:t.s)cin>>v;
      for(auto& v:t.c)cin>>v;
      for(auto& v:t.label)cin>>v;
      assert(cin);++k;
      bool good=t.fill();
      bool b=t.build();
      if(!good){++empty;continue;}
      ++ranks[{t.rank,t.n}];
      if(!b)continue;
      ++ok;t.solve(0);
      tries+=t.tried;solved+=t.solved;found+=t.hits;
   }
   for(auto [v,a]:ranks)cout<<"rank "<<v.first<<' '<<v.second<<' '<<a<<'\n';
   cout<<"result "<<k<<' '<<empty<<' '<<ok<<' '<<solved<<' '<<tries<<' '<<found<<"\n";
   cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
