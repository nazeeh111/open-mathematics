// Independent check of the 303 nonconstant center cases.  Keep only the
// first six ordinary centered moments.  Use degrees 4, 5, 7, 8 in the lag.
// Test the remaining sign choices on exact cyclic integer intersections.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using R=array<int,9>;
using Q=array<int,8>;
int rem(int n){int v=n%37;return v<0?v+37:v;}
int inverse(int n){for(int i=1;i<37;++i)if(rem(n*i)==1)return i;abort();}

struct Label{int a,b;U x;};
map<int,vector<Label>> rows;
void init(){
   U o[13]={1};
   int n=0;
   for(int i=1;i<37;++i){
      int v=min({i,(10*i)%37,(26*i)%37});
      if(v==i)o[++n]=(U(1)<<i)|(U(1)<<(10*i%37))|(U(1)<<(26*i%37));
   }
   assert(n==12);
   for(int m=1;m<8191;++m){
      U w=0;
      for(int j=0;j<13;++j)if((m>>j)&1)w|=o[j];
      int a=0,b=0;
      for(int j=0;j<37;++j)if(w>>j&1){
          int k=j*j*j%37;
          a-=2*k;b-=2*k*k;
      }
      rows[37-2*__builtin_popcountll(w)].push_back({rem(a),rem(b),w});
   }
}
struct Group{U word[6];int n=0;};
struct Domain{
   vector<int> first,second[37];
   Group g[37][37];
   void setup(int weight,int shift){
      for(auto [a,b,x]:rows.at(weight)){
         if(second[a].empty())first.push_back(a);
         auto& s=g[a][b];
         if(!s.n)second[a].push_back(b);
         assert(s.n<6);
         s.word[s.n++]=((x<<shift)|(x>>(37-shift)))&((U(1)<<37)-1);
      }
   }
};
struct Basis{
  R a[8]{};
  Q row[8]{};
  int r=0,n=0;
  R piv{},choice{};
  void prep(R x){
     for(int i=0;i<8;++i)row[i][i]=1;
     R sorted={8,7,6,5,4,3,2,1,0};
     stable_sort(sorted.begin(),sorted.end(),[&x](int j,int k){return abs(x[j])<abs(x[k]);});
     for(int i:sorted){
        int t=r;while(t<8&&!rem(a[t][i]))++t;
        if(t==8){choice[n++]=i;continue;}
        swap(a[r],a[t]);swap(row[r],row[t]);
        int m=inverse(a[r][i]);
        for(int& z:a[r])z=rem(z*m);
        for(int& z:row[r])z=rem(z*m);
        for(int j=0;j<8;++j)if(j!=r){
           int s=a[j][i];
           for(int k=0;k<9;++k)a[j][k]=rem(a[j][k]-s*a[r][k]);
           for(int k=0;k<8;++k)row[j][k]=rem(row[j][k]-s*row[r][k]);
        }
        piv[r++]=i;
     }
     assert(n==9-r);
  }
  bool rhs(Q b,Q& c)const{
     for(int i=0;i<8;++i){
        int v=0;
        for(int j=0;j<8;++j)v+=row[i][j]*b[j];
        c[i]=rem(-v);
        if(i>=r&&c[i])return false;
     }
     return true;
  }
};
struct Check{
 R x,c,u,v;
 Domain d[9];Basis b[2];
 Q cu{},cv{};
 R f[8]{},l[8]{};
 Group* p[9]{};
 U a[9],step1=0,step2=0,tested=0,hits=0;
 int count(int h,int j){
    int z=0;for(int i=0;i<9;++i){
        U y=a[(i+h)%9];
        z+=__builtin_popcountll(a[i]&((y>>j)|(y<<(37-j))));
    }
    return z;
 }
 void visit(int j){
    if(j<9){
       auto& t=*p[j];
       for(int k=0;k<t.n;++k){a[j]=t.word[k];visit(j+1);}
       return;
    }
    ++tested;
    for(int h:{4,2,3,1})for(int r=1;r<37;++r)if(count(h,r)!=count(h,10*r%37))return;
    cout<<"word";
    for(auto m:a)cout<<' '<<m;
    cout<<"\n";++hits;
 }
 void solve(int h,int pos){
    auto& M=b[h];auto& z=h?v:u;auto& rhs=h?cv:cu;
    if(pos<M.n){
       int i=M.choice[pos];
       for(int t:(h?d[i].second[u[i]]:d[i].first)){
          z[i]=t;solve(h,pos+1);
       }
       return;
    }
    for(int j=0;j<M.r;++j){
       int y=rhs[j];
       for(int k=0;k<M.n;++k)y-=z[M.choice[k]]*M.a[j][M.choice[k]];
       int i=M.piv[j];
       z[i]=rem(y);
       if(h?!d[i].g[u[i]][z[i]].n:d[i].second[z[i]].empty())return;
    }
    if(h){
       ++step2;
       for(int k=0;k<9;++k)p[k]=&d[k].g[u[k]][v[k]];
       visit(0);return;
    }
    ++step1;
    Q rhs2=cv0;
    for(int t=0;t<8;++t){
       for(int j=0;j<9;++j){
          int k=(j+1+t/2)%9;
          rhs2[t]+=u[j]*(f[t][j]+l[t][j]*u[k]);
       }
       rhs2[t]=rem(rhs2[t]);
    }
    if(b[1].rhs(rhs2,cv))solve(1,0);
 }
 Q cv0{};
 void run(){
    Q init3{};
    for(int i=0;i<9;++i){
       d[i].setup(x[i],c[i]);
       for(int t=0;t<8;++t){
          int j=(i+1+t/2)%9;
          int e[9]={1};
          for(int k=1;k<=8;++k)e[k]=rem(e[k-1]*(c[j]-c[i]));
          int u=rem((t%2?10:4)*e[1+t%2]),v=rem((t%2?28:7)*e[1+t%2]);
          int y=rem((t%2?56:35)*e[4+t%2]);
          init3[t]+=x[j]*x[i]*e[4+t%2];cv0[t]+=x[j]*x[i]*e[7+t%2];
          b[0].a[t][j]+=u*x[i];b[0].a[t][i]-=u*x[j];
          b[1].a[t][j]+=v*x[i];b[1].a[t][i]+=v*x[j];
          f[t][j]+=y*x[i];f[t][i]-=y*x[j];
          l[t][i]=rem(-20*v);
       }
    }
    for(auto& a:b)a.prep(x);
    for(auto& a:init3)a=rem(a);
    if(b[0].rhs(init3,cu))solve(0,0);
 }
};
int main(){
  init();
  int i=0,h;
  string tag;
  while(cin>>tag&&tag=="case"){
     Check check{};
     cin>>h;for(auto& v:check.x)cin>>v;
     for(auto& v:check.c)cin>>v;
     assert(cin);check.run();
     cout<<"checked "<<i++<<' '<<check.b[0].r<<' '<<check.b[1].r<<' '
         <<check.step1<<' '<<check.step2<<' '<<check.tested<<' '<<check.hits<<endl;
  }
  cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
