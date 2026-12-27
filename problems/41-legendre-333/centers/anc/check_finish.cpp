// Verify the last sign lifts using two binomial coefficients of the
// defect polynomial, then direct cyclic intersections on the masks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using R=array<int,9>;
constexpr U all=(U(1)<<37)-1;
int m(int h){return (h%37+37)%37;}
int inverse[37];
U rot(U x,int j){return ((x>>j)|(x<<(37-j)))&all;}
int w(U a,U b,int d){return __builtin_popcountll(a&rot(b,d));}
struct Block {vector<int> v;vector<U> masks[37];};
map<pair<int,int>,Block> library;
struct Aux {
   R a{},b{};
};
Aux binom[37];
Aux make(U x){
   Aux out;
   while(x){
      int j=__builtin_ctzll(x);
      for(int t=0;t<9;++t){
         out.a[t]+=binom[j].a[t];
         out.b[t]+=binom[j].b[t];
      }
      x&=x-1;
   }
   for(int& t:out.a)t=m(t);
   for(int& t:out.b)t=m(t);
   return out;
}
void setup(){
   for(int i=1;i<=36;++i)for(int j=1;j<=36;++j)if(i*j%37==1)inverse[i]=j;
   for(int i=0;i<=36;++i){
      int a=1,b=1;
      for(int h=0;h<=8;++h){
          binom[i].a[h]=a;binom[i].b[h]=b;
          a=m(a*(i-h)*inverse[h+1]);
          b=m(b*(10*i-h)*inverse[h+1]);
      }
   }
   vector<U> orbs={1};
   for(int j=1;j<37;++j)if(j<10*j%37&&j<26*j%37)orbs.push_back((U(1)<<j)|(U(1)<<(10*j%37))|(U(1)<<(26*j%37)));
   assert(orbs.size()==13);
   for(int i=1;i<8191;++i){
      U x=0;
      for(int k=0;k<13;++k)if(i>>k&1)x|=orbs[k];
      int t=make(x).a[3];
      // The lower ordinary moments at 1 and 2 vanish on a centered orbit.
      auto& y=library[{37-2*__builtin_popcountll(x),m(-12*t)}];
      int s=make(x).a[6];
      if(y.masks[s].empty())y.v.push_back(s);
      y.masks[s].push_back(x);
   }
}
struct Pair{
   Aux p,n;
   void set(U x,int h){
      p=make(rot(x,m(-h)));
      U r=0;
      while(x){
         r|=U(1)<<m(-h-__builtin_ctzll(x));
         x&=x-1;
      }
      n=make(r);
   }
};
int dot(const Aux& x,const Aux& y,int k){
   int z=0;
   for(int j=0;j<=k;++j)z+=x.a[j]*y.a[k-j]-x.b[j]*y.b[k-j];
   return m(z);
}
struct Check{
   R s,c;
   array<U,9> y,a{};
   Block* b[9]{};
   Pair raw[9];
   int M[8][10]{};
   R piv{},freepos{},label{},d{};
   int rank=0,f=0;
   U good=0,visited=0,hits=0;
   bool build(){
      R perm{};
      int n=0;
      for(int i=0;i<9;++i){
          if(y[i]<37){
             auto p=library.find({s[i],int(y[i])});if(p==library.end())return false;
             b[i]=&p->second;
             d[i]=b[i]->v.front();
             a[i]=b[i]->masks[d[i]][0];
             if(b[i]->v.size()>1)perm[n++]=i;
          }else a[i]=y[i]-37;
          raw[i].set(a[i],c[i]);
          assert(37-2*__builtin_popcountll(a[i])==s[i]);
          a[i]=rot(a[i],m(-c[i]));
      }
      for(int r=1;r<=4;++r)for(int q=7;q<=8;++q){
         auto& v=M[(r-1)*2+q-7];
         for(int i=0;i<9;++i)v[9]=m(v[9]-dot(raw[i].n,raw[(i+r)%9].p,q));
      }
      for(int t=0;t<n;++t){
          int i=perm[t];
          auto z=b[i]->v[1];Pair alt;alt.set(b[i]->masks[z][0],c[i]);
          for(int r=1;r<=4;++r){
             int l=(i+9-r)%9,h=(i+r)%9;
             for(int q=7;q<=8;++q){
                int u=dot(raw[l].n,alt.p,q)+dot(alt.n,raw[h].p,q)
                      -dot(raw[l].n,raw[i].p,q)-dot(raw[i].n,raw[h].p,q);
                M[(r-1)*2+q-7][i]=m(u*inverse[m(z-d[i])]);
             }
          }
      }
      stable_sort(perm.begin(),perm.begin()+n,[&](int i,int j){return b[i]->v.size()>b[j]->v.size();});
      for(int t=0;t<n;++t){
         int i=perm[t],j=rank;
         while(j<8&&!M[j][i])++j;
         if(j==8){freepos[f++]=i;continue;}
         swap(M[j],M[rank]);
         int a=inverse[M[rank][i]];
         for(int& v:M[rank])v=m(v*a);
         for(int j=0;j<8;++j)if(j!=rank){
            int k=M[j][i];
            for(int h=0;h<10;++h)M[j][h]=m(M[j][h]-k*M[rank][h]);
         }
         piv[rank++]=i;
      }
      for(int j=rank;j<8;++j)if(M[j][9])return false;
      return true;
   }
   int count(int h,int k)const{
      int s=0;
      for(int i=0;i<9;++i)s+=w(a[i],a[(i+h)%9],k);
      return s;
   }
   void test(int i){
      while(i<9&&!b[i])++i;
      if(i<9){
          for(U x:b[i]->masks[m(d[i]+label[i])]){
             a[i]=rot(x,m(-c[i]));test(i+1);
          }
          return;
      }
      ++visited;
      for(int r:{2,4,1,3,0})for(int k=1;k<37;++k)if(count(r,k)!=count(r,k*10%37))return;
      ++hits;cout<<"word";for(U x:a)cout<<' '<<x;cout<<'\n';
   }
   void run(int j=0){
      if(j<f){
         int i=freepos[j];
         for(int v:b[i]->v){label[i]=m(v-d[i]);run(j+1);}
         return;
      }
      for(int t=0;t<rank;++t){
          int v=M[t][9];
          for(int k=0;k<f;++k)v-=M[t][freepos[k]]*label[freepos[k]];
          int i=piv[t];label[i]=m(v);
          if(b[i]->masks[m(d[i]+label[i])].empty())return;
      }
      ++good;test(0);
   }
};
int main(){
   setup();
   string tag;int n=0;
   U good=0,visited=0,hits=0;
   while(cin>>tag){
      Check c{};
      assert(tag=="case");
      for(int& x:c.s)cin>>x;
      for(int& x:c.c)cin>>x;
      for(U& x:c.y)cin>>x;
      assert(cin);
      if(c.build())c.run();
      ++n;good+=c.good;visited+=c.visited;hits+=c.hits;
   }
   cout<<"checked "<<n<<' '<<good<<' '<<visited<<' '<<hits<<endl;
   cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
