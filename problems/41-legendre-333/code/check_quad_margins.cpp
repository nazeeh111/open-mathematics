// A ternary linear condition obtained by multiplying by an annihilator.
// Use disjoint partial sequences. No row operations or determinant tests.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using I=int64_t;
using U=uint64_t;
using Row=array<int,37>;
using Options=array<vector<int>,37>;
void need(bool b){if(!b){cerr<<"failed margin audit\n";exit(2);}}
int md(int t){return (t%3+3)%3;}
int sq(int n){return n*n;}
int sum(const Row& r){int a=0;for(int x:r)a+=x;return a;}
Row ac(const Row& x){
   Row a{};
   for(int i=0;i<37;i++)for(int j=0;j<37;j++)a[(37+i-j)%37]+=x[i]*x[j];
   return a;
}
Row times(const Row& x,const Row& y){
   Row a{};
   for(int i=0;i<37;i++)for(int j=0;j<37;j++)a[(i+j)%37]+=x[i]*y[j];
   return a;
}
Row ann(const Row& s){
   Row x{};for(int j=1;j<37;j++)x[j]=-1;for(int j=1;j<37;j++)x[j*j%37]=1;
   for(int sign:{1,-1}){
      Row a{};
      for(int j=1;j<37;j++)a[j]=-1+sign*x[j];
      bool ok=true;
      for(int k:times(a,s))if(k%3)ok=false;
      if(ok)return a;
   }
   need(false);return {};
}
Row unit(){Row a{};a[0]=1;return a;}
Row first(const Options& v){
   Row a{};
   for(int i=0;i<37;i++)a[i]=v[i][0];
   return a;
}
Row test[18];
bool positive(const Row& c){
   for(auto& u:test){
      I z=0;
      for(int j=0;j<37;j++)z+=I(u[j])*((j?-18:650)-c[j]);
      if(z<0)return false;
   }
   return true;
}
// Two disjoint 19-bit masks store a vector over F3.
struct Key{
   U v=0;
   Key inverse()const{return {(v>>19)|((v&524287)<<19)};}
   Key operator+(const Key& b)const{
      U p=v^b.v;
      return {(p&~Key{p}.inverse().v)|Key{v&b.v}.inverse().v};
   }
   static Key make(const Row& u){
       Key k;
       for(int j=0;j<19;j++){
          need(md(u[j])==md(u[(37-j)%37]));
          if(md(u[j]))k.v|=1ull<<(j+19*(md(u[j])-1));
       }
       return k;
   }
   U label(int s,int e)const{
      need(abs(s)<1024&&0<=e&&e<256);
      return v|(U(1024+s)<<38)|(U(e)<<49);
   }
};
struct Chunk{int sum,extra;Key k;U letters;};
struct Table{
    Row ref,p;
    int E,cap;
    vector<int> slots[2];
    vector<Chunk> sides[2];
    vector<Chunk> opts[37];
    unordered_multimap<U,U> right;
    Options values;
    void fill(int h,int j,Chunk a){
        if(a.extra>cap)return;
        if(j==int(slots[h].size())){sides[h].push_back(a);return;}
        for(Chunk b:opts[slots[h][j]])fill(h,j+1,{a.sum+b.sum,a.extra+b.extra,
            a.k+b.k,a.letters|(b.letters<<(2*j))});
    }
    Table(const Options& w,const Row& inv,int maxe):ref(first(w)),p(inv),values(w){
        E=ac(ref)[0];cap=(maxe-E)/24;need(0<=cap&&cap<=16);
        Row r=times(p,ref);
        int id=0;
        for(int n=4;n>=2;n--)for(int i=0;i<37;i++)if(int(w[i].size())==n){
            slots[id%2].push_back(i);id++;
            for(int j=0;j<n;j++){
               int t=(w[i][j]-ref[i])/6;
               int cost=(sq(w[i][j])-sq(ref[i]))/24;
               need(ref[i]+6*t==w[i][j]&&cost>=0&&sq(ref[i])+24*cost==sq(w[i][j]));
               Row z{};for(int k=0;k<37;k++)z[k]=t*(r[(i+k)%37]+r[(i+37-k)%37]);
               opts[i].push_back({t,cost,Key::make(z),U(j)});
            }
        }
        for(int i=0;i<2;i++)fill(i,0,{0,0,{},0});
        right.reserve(sides[1].size());
        for(auto& t:sides[1])right.emplace(t.k.label(t.sum,t.extra),t.letters);
    }
    template<class F> void each(const Row& needc,int n,int en,F accept){
       Row c=ac(ref);
       for(int j=0;j<37;j++){
           if((needc[j]-c[j])%6)return;
           c[j]=(needc[j]-c[j])/6;
       }
       if((n-sum(ref))%6)return;
       int t=(n-sum(ref))/6;
       Key q=Key::make(times(p,c));
       int limit=en<0?cap:(en-E)/24;
       if(en>=0)need(E+24*limit==en);
       for(auto& x:sides[0])if(x.extra<=limit){
           Key r=q+x.k.inverse();
           for(int e=en<0?0:limit-x.extra;e<=limit-x.extra;e++){
               auto it=right.equal_range(r.label(t-x.sum,e));
               for(auto j=it.first;j!=it.second;j++){
                   auto a=ref;
                   for(int l=0;l<2;l++){
                       U m=l?j->second:x.letters;
                       for(int k:slots[l]){a[k]=values[k][m&3];m>>=2;}
                       need(!m);
                   }
                   need(sum(a)==n);accept(a);
               }
           }
       }
    }
    void control(){
       // Reconstruct a chosen word in the allowed lists using its exact key.
       Row s=ref;
       for(int j=1;j<37;j+=2)for(int z:values[j])if(z==-ref[j])s[j]=z;
       bool ok=false;
       each(ac(s),sum(s),E,[&](const Row& a){if(s==a)ok=true;});
       need(ok);
    }
};
Row difference(const Row& r){Row c;for(int i=0;i<37;i++)c[i]=(i?-18:650)-r[i];return c;}
int main(){
   for(int k=0;k<18;k++){
       Row s;for(int& w:s)need(bool(cin>>w)&&abs(w)<=10000);
       test[k]=ac(s);
   }
   int id;
   while(cin>>id){
       Options X,Y;
       for(auto z:{&X,&Y})for(auto& v:*z){
           int n;need(bool(cin>>n)&&n>=1&&n<=4);
           while(n--){int k;need(bool(cin>>k)&&k%2&&abs(k)<=9);v.push_back(k);}
           sort(v.begin(),v.end(),[](int a,int b){return sq(a)<sq(b)||(sq(a)==sq(b)&&a>b);});
       }
       I na=0,nb=0,nc=0,nd=0;
       if(id<100){
          Table t(X,unit(),469);t.control();
          Row want{};want.fill(17);want[0]=1;
          t.each(want,1,-1,[&](auto a){na++;if(positive(ac(a)))nb++;});
       }else{
          Table u(Y,ann(first(X)),445);u.control();
          vector<Row> ok;
          u.each(difference(ac(first(X))),1,-1,[&](auto y){
             na++;Row d=ac(y);
             if(positive(d)){ok.push_back(difference(d));nb++;}
          });
          cout<<"outer "<<id<<" "<<na<<" "<<nb<<endl;
          int e=0;for(auto& c:ok)e=max(e,c[0]);need(e>0&&e<=445);
          Table t(X,unit(),e);t.control();
          for(auto& c:ok)t.each(c,1,c[0],[&](auto a){
              nc++;if(ac(a)==c){cout<<"pair "<<id<<endl;nd++;}
          });
       }
       cout<<"done "<<id<<" "<<na<<" "<<nb<<" "<<nc<<" "<<nd<<endl;
   }
}
